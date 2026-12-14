"""A second, clipping-independent, certificate of high_6 coverage.
Check every rejected partial rank by a nonnegative integer dual and every
retained triangulation by exact facet gluing. The scipy call, used only by
--generate, finds supports. Verification uses integer arithmetic only.
"""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import json
import sys

from target168_gateaudit_high import dot,lt,neg,primitive,base,h,U

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"results/target168_gateaudit_high_closed.json"
DUAL=ROOT/"results/target168_gateaudit_high_closed_duals.json"


def signed_det(matrix):
    n=len(matrix)
    if n==0:return 1
    current=list(map(list,matrix))
    sign=divisor=1
    for k in range(n-1):
        p=next((j for j in range(k,n) if current[j][k]),None)
        if p is None:return 0
        if p!=k:
            current[k],current[p]=current[p],current[k]
            sign=-sign
        a=current[k][k]
        for j in range(k+1,n):
            for r in range(k+1,n):
                v=current[j][r]*a-current[j][k]*current[k][r]
                assert v%divisor==0
                current[j][r]=v//divisor
        divisor=a
    return sign*current[-1][-1]


def positive_null(rows):
    n=len(rows[0])
    r=len(rows)
    if r>n+1:return None
    for cols in combinations(range(n),r-1):
        m=[tuple(v[j] for j in cols) for v in rows]
        v=[(-1)**i*signed_det(m[:i]+m[i+1:]) for i in range(r)]
        if not any(v):continue
        if max(v)<0:v=[-x for x in v]
        if min(v)<=0:return None
        if all(not sum(w*h[j] for h,w in zip(rows,v)) for j in range(n)):
            g=gcd(*v)
            return [w//g for w in v]
        return None
    return None


def discover(H):
    from scipy.optimize import linprog
    import numpy as np
    n=len(H[0])
    rows=list(H)+[tuple(int(i==j) for j in range(n)) for i in range(n)]
    array=np.array(rows,dtype=float)
    array/=np.max(np.abs(array),axis=1,keepdims=True)
    Aeq=np.vstack([array.T,np.ones(len(rows))])
    sol=linprog(np.zeros(len(rows)),A_eq=Aeq,b_eq=[0]*n+[1],method="highs")
    assert sol.success,H
    S=[i for i,u in enumerate(sol.x) if u>1e-10]
    for r in range(len(S),0,-1):
        for ids in combinations(S,r):
            v=positive_null([rows[i] for i in ids])
            if v:
                return [[i,w] for i,w in zip(ids,v) if i<len(H)]
    raise ValueError((H,sol.x))


def check_dual(H,pairs):
    assert pairs and all(0<=i<len(H) and type(w)==int and w>0 for i,w in pairs)
    assert all(sum(H[i][j]*w for i,w in pairs)<=0 for j in range(len(H[0])))


def facet_coordinates(simplex):
    """The two integer identities in GateAuditSpectrum.FacetCell."""
    d=lcm(*(sum(v) for v in simplex))
    Z=tuple(tuple(a*d//sum(v) for a in v) for v in simplex)
    assert all(sum(v)==d for v in Z)
    n=len(Z)
    det=signed_det(Z)
    assert det
    D=abs(det)
    def cofactor(i,j):
        M=[r[:j]+r[j+1:] for r in Z[:i]+Z[i+1:]]
        return (-1)**(i+j)*signed_det(M)
    L=tuple(tuple((1 if det>0 else -1)*d*cofactor(i,j) for j in range(n))
            for i in range(n))
    for i in range(n):
        for j in range(n):
            assert dot(L[i],Z[j])==d*D*(i==j)
            assert sum(L[r][i]*Z[r][j] for r in range(n))==d*D*(i==j)
    return L


def boundary(H,cells,spec):
    assert cells
    k=len(H[0])
    outside=0
    interior=defaultdict(list)
    for simplex in cells:
        assert len(simplex)==k and signed_det(simplex)!=0
        for v in simplex:
            assert min(v)>0 and all(dot(v,g)>=0 for g in H), (spec,v)
        L=facet_coordinates(simplex)
        for i,extra in enumerate(simplex):
            edge=tuple(sorted(simplex[:i]+simplex[i+1:]))
            if any(all(dot(g,v)==0 for v in edge) for g in H):
                outside+=1
                continue
            interior[edge].append((signed_det(edge+(extra,)),extra,L[i]))
    for edge,ds in interior.items():
        assert len(ds)==2 and ds[0][0]*ds[1][0]<0,(spec,edge,ds)
        assert dot(ds[0][1],ds[1][2])<0 and dot(ds[1][1],ds[0][2])<0
    assert outside+2*len(interior)==k*len(cells)
    return outside,len(interior)


def mask_root(k,a,maximal):
    return list(base(k,U-2*a)[1])+[lt(k,m,a) for m in maximal]


def extend(H,k,t,j):
    return H+([lt(k,1<<(j-1),t)] if j else [])+(
        [neg(lt(k,1<<j,t))] if j<k else [])


def verify(generate=False):
    duals={} if generate else json.loads(DUAL.read_bytes())
    seen=set()
    report=[]
    for row in h.ROWS:
        T,a,u,I,c,d,e,f,r,*orders=row
        labels=[U-a-I-20,208000]+([U-2*a+u] if r else [])
        rows=[]
        for k in range(2,U//(U-2*a)+1):
            parents=h.leaves(k) if k>=3 else [(0,[],[1])]
            buckets=defaultdict(list)
            for idx,m,test,sl in h.pieces(k,a,labels):
                assert tuple(m)==tuple(parents[idx][1])
                assert len(labels)==len(test) and all(0<=j<=k for j in test)
                buckets[(idx,test)].append(tuple(primitive(v) for v in sl))
            tally=dict(k=k,used=0,wall=0,pairs=0,rejected=0,simplices=0)
            def extend_all(idx,q,H):
                name=".".join(map(str,(T,k,idx,*q)))
                if not any(i==idx and test[:len(q)]==q for i,test in buckets):
                    assert name not in seen
                    seen.add(name)
                    if generate:duals[name]=discover(H)
                    check_dual(H,duals[name])
                    tally["rejected"]+=1
                    return
                if len(q)==len(labels):
                    cells=buckets[idx,q]
                    ext,sides=boundary(H,cells,name)
                    tally["wall"]+=ext
                    tally["pairs"]+=sides
                    tally["used"]+=1
                    tally["simplices"]+=len(cells)
                    return
                for j in range(k+1):
                    extend_all(idx,(*q,j),extend(H,k,labels[len(q)],j))
            for idx,(_,_,maximal) in enumerate(parents):
                extend_all(idx,(),mask_root(k,a,maximal))
            assert tally["used"]==len(buckets)
            rows.append(tally)
        report.append(dict(T=T,rows=rows))
    assert seen==duals.keys()
    if generate:DUAL.write_text(json.dumps(duals,sort_keys=True,separators=(",",":"))+"\n",encoding="utf8")
    totals={key:sum(item[key] for rec in report for item in rec["rows"])
            for key in ("used","wall","pairs","rejected","simplices")}
    assert totals==dict(used=389,wall=3626,pairs=967,rejected=2086,simplices=1211)
    files=[Path(__file__),DUAL,ROOT/"target168_rough_high.py",ROOT/"target168_rough_chamber.py",
           ROOT/"results/target168_wide_classes.json"]
    return dict(totals=totals,report=report,
                sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=="__main__":
    assert sys.argv[1:] in ([],["--generate"])
    result=verify(len(sys.argv)>1)
    OUT.write_text(json.dumps(result,indent=1)+"\n",encoding="utf8")
    print(result["totals"])
