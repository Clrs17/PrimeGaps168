"""Fixed-point replay of all original 1211 high_6 simplex upper prices.
Use the original rank chambers, coefficients, determinant and tree cuts.
Independent recomputation of geometry is in target168_gateaudit_high.py.
The aggregate numbers are diagnostics for a Lean integer certificate."""
from hashlib import sha256
from math import prod,lcm
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import json
import target168_rough_high as high
from target168_gateaudit_low_tree import children,ceil

ROOT=Path(__file__).resolve().parent
OUT=ROOT/"results/target168_gateaudit_high_tree.json"


def moment(pts,d,scale):
    n=len(pts)
    B=26*d
    V=[B-sum(max(B-125*u,0) for u in z) for z,h in pts]
    if not (min(V)>0 and 249*min(V)**2>=B**2):
        V=[0]*n
    W=[]
    for (z,h),r in zip(pts,V):
        assert min(z)>0 and sum(z)==d
        den=prod(z)*(B**2+249*r**2)
        num=250*d**n*B**2
        W.append(scale*num//den+1)
    A=[h for z,h in pts]
    H=sum(A)
    return ((H*H+sum(x*x for x in A))*sum(W)+
            2*H*sum(x*w for x,w in zip(A,W))+
            2*sum(x*x*w for x,w in zip(A,W)))


def leaf_eval(row,k,sm,rank,z,scale):
    value=high.evaluate(row,sm,rank,k)
    d=lcm(*(map(sum,z)))
    points=[tuple(Q(v,sum(x)) for v in x) for x in z]
    a,v=map(list,zip(*(value(p) for p in points)))
    for pt,r in zip(points,v):
        assert r==1-sum(max(1-u*125/26,0) for u in pt)
    e=lcm(*(x.denominator for x in a))
    start=tuple((tuple(int(c*d) for c in pt),int(x*e)) for pt,x in zip(points,a))
    depth=max(0,8-k)
    def go(pts,m):
        if m==0:return moment(pts,d*2**depth,scale)
        i,j=max(combinations(range(k),2),key=lambda pr:sum(
            (x-y)**2 for x,y in zip(pts[pr[0]][0],pts[pr[1]][0])))
        return sum(go(q,m-1) for q in children(pts,i,j))
    P=go(start,depth)
    D=2**depth*(e*2**depth)**2*scale*k*(k+1)*(k+2)
    vol=high.volume(z)
    actual=vol*high.upper(points,a,v,depth)
    cap=vol*Q(P,D)
    assert actual<=cap
    return ceil(actual*10**14),ceil(cap*10**14),cap-actual


def verify(scale):
    src=ROOT/"results/target168_rough_high_6.json"
    records=json.loads(src.read_bytes())["rows"]
    out=[]
    for i,(row,rec) in enumerate(zip(high.ROWS,records),6):
        T,a,u,I,c,_,_,_,r,*_=row
        labels=[10**6-a-I-20,high.S]+([10**6-2*a+u] if r else [])
        assert rec["T"]==T
        pieces=[]
        for piece in rec["pieces"]:
            k=piece["k"]
            rows=[leaf_eval(row,k,sm,rank,z,scale)
                  for index,sm,rank,z in high.pieces(k,a,labels)]
            assert len(rows)==piece["simplices"]
            orig=sum(x[0] for x in rows)
            bound=sum(x[1] for x in rows)
            extra=sum(x[2] for x in rows)
            assert orig==piece["cost_1e14"]
            pieces.append(dict(k=k,simplices=len(rows),units=bound,
                               lost_units=bound-orig,error=float(extra)))
        out.append(dict(k=i,T=T,pieces=pieces))
    assert len(out)==12
    count=sum(r["simplices"] for p in out for r in p["pieces"])
    assert count==1211
    return dict(scale=scale,count=count,sha256=sha256(src.read_bytes()).hexdigest(),rows=out)


if __name__=="__main__":
    result=verify(10**18)
    lost=sum(p["lost_units"] for r in result["rows"] for p in r["pieces"])
    print("simplices",result["count"],"excess price units",lost)
    assert lost==0
    OUT.write_text(json.dumps(result,indent=1)+"\n",encoding="utf8")
