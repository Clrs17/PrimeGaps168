"""Independent exact check of target168_rough_high.py, no precomputed leaves.
The actual 37-owner analytic prerequisites are separate from this integral.
Reconstruct the ordered chamber from *every complementary pair*, clip using
ranks of active homogeneous constraints, and compute the volume with another
fan. Then evaluate all original parent simplices by the ordered cubic moment.
"""
from pathlib import Path
from math import factorial, gcd, prod
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction as F
from hashlib import sha256
from collections import Counter
import json, sys
import target168_rough_high as h

ROOT=Path(__file__).resolve().parent
U=10**6
S=F(208,1000)
G=F(4,1000)
def primitive(x):
    g=gcd(*x)
    return tuple(y//g for y in x)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def idx(x):return tuple(i for i in range(x.bit_length()) if (x>>i)&1)
def lt(k,mask,a):
    return tuple(a-U*((mask>>j)&1) for j in range(k))
def neg(x):return tuple(-v for v in x)
def rank(A):
    # Row elimination by integer combinations; primitive normalizations at each step.
    R={}
    for row in A:
        while any(row):
            j=next(i for i,w in enumerate(row) if w)
            if j not in R:
                R[j]=row
                break
            p=R[j]
            z=tuple(a*p[j]-b*row[j] for a,b in zip(row,p))
            row=primitive(z) if any(z) else z
    return len(R)

def base(k,l):
    # z0>=l, z_{i+1}>=z_i, sum z_i=1. Generate vertices by one released inequality.
    H=(neg(lt(k,1,l)),)+tuple(tuple((j==i+1)-(j==i) for j in range(k)) for i in range(k-1))
    V=set()
    for r in range(k):
        w=primitive(tuple(l*(k-r) if j<r else U-r*l for j in range(k)))
        assert sum(dot(w,g)>0 for g in H)==1
        V.add(w)
    return frozenset(V),H
def clip(P,g):
    if not P:return None
    V,H=P
    d={v:dot(v,g) for v in V}
    if max(d.values())<=0:return None
    if min(d.values())>=0:return P
    M={v for v in V if d[v]>=0}
    k=len(g)
    B={v:frozenset(row for row in H if dot(row,v)==0) for v in V}
    for p in V:
      if d[p]<=0:continue
      for q in V:
        if d[q]>=0:continue
        # Two endpoints span an edge exactly at rank k-2.
        active=B[p]&B[q]
        if len(active)<k-2 or rank(active)!=k-2:continue
        w=primitive(tuple(d[p]*b-d[q]*a for a,b in zip(p,q)))
        assert dot(g,w)==0 and rank((*active,g))==k-1
        M.add(w)
    assert rank(M)==k
    return frozenset(M),H+(g,)
def cut_all(k,a,labels):
    full=(1<<k)-1
    L=U-2*a
    if k*L>=U:return
    # For k>=3 keep only the all-singletons-small branch.
    P=clip(base(k,L),lt(k,1 if k==2 else (1<<(k-1)),a))
    if not P:return
    Q=[P]
    if k>=3:
      for m in range(1,1<<(k-1)):
        if m.bit_count()==1:continue
        root=(lt(k,m,a),lt(k,full^m,a))
        Q=[p for R in Q for g in root if (p:=clip(R,g))]
    for a0 in labels:
      for j in range(k):
        g=lt(k,1<<j,a0)
        Q=[p for R in Q for row in [g,neg(g)] if (p:=clip(R,row))]
    for V,H in Q:
        assert all(dot(g,v)>=0 for v in V for g in H)
        yield V,H
def ratio(v):return tuple(F(t,sum(v)) for t in v)
def det(M):
    # Laplace expansion, independent of the primary pivoting algorithm.
    k=len(M)
    @lru_cache(None)
    def step(cols):
        if not cols:return 1
        i=k-len(cols)
        return sum((-1)**j*M[i][c]*step(cols[:j]+cols[j+1:]) for j,c in enumerate(cols))
    return abs(step(tuple(range(k))))
def piecevol(M):
    # Full barycentric determinant, in z_1...z_{k-1}.
    return F(det(M),factorial(len(M)-1)*prod(sum(v) for v in M))
def fanvol(V,H):
    # Independent fan with lexicographic apex and exact-rank facets.
    k=len(next(iter(V)))
    cuts=[frozenset(v for v in V if dot(v,g)==0) for g in H]
    def fan(Fs,r):
        if len(Fs)==r:
            yield tuple(Fs)
            return
        apex=min(Fs)
        for S0 in set(B&Fs for B in cuts if apex not in B):
            if len(S0)<r-1 or rank(S0)!=r-1:continue
            for sl in fan(S0,r-1):
                yield (apex,*sl)
    val=0
    for sl in fan(V,k):
        area=piecevol(sl)
        assert area>0
        val+=area
    assert val>0
    return val

def book(row,V):
    T,a,u,I,c,d,e,f,r,*orders=row
    k=len(next(iter(V)))
    full=(1<<k)-1
    centre=[sum(v[i] for v in V) for i in range(k)]
    N=sum(centre)
    L=U-2*a;zeta=U-a-I-20;cut=L+u
    assert all(t*U>L*N for t in centre)
    assert 3*L>208000 and L<zeta<2*L
    if r:assert cut<=2*L
    else:assert e==f==0
    vals=[]
    for m in range(full+1):
        y=sum(centre[j] for j in idx(m))
        z=U*y
        assert z<a*N or z>(U-a)*N
        vals.append(z)
    sm=[m for m,t in enumerate(vals) if t<a*N]
    # Physical U labels: choose any proper nonempty external submask K.
    n=Counter()
    for m,t in enumerate(vals):
        if t<a*N:continue
        sub=m
        hits=[]
        while sub:
            if vals[sub]<zeta*N and vals[m^sub]<a*N:hits.append(sub)
            sub=(sub-1)&m
        if hits:
            assert all(v.bit_count()==1 for v in hits)
            assert all(vals[m^(1<<i)]<a*N for i in idx(m))
            n[m.bit_count()]+=1
    assert all(2<=m<=5 or m==6 and orders[-1]==0 for m in n)
    # Count every unordered three-part partition by first occurrence of labels.
    def rec(j,b):
        if j==k:
            if len(b)==3 and min(vals[m] for m in b)<cut*N:
                assert any(m.bit_count()==1 and vals[m]<cut*N for m in b)
                return 1
            return 0
        total=0
        for i in range(min(len(b)+1,3)):
            z=b+(0,) if i==len(b) else b
            z=z[:i]+(z[i]+(1<<j),)+z[i+1:]
            if vals[z[i]]<a*N:total+=rec(j+1,z)
        return total
    nr=rec(0,()) if r else 0
    # t(B) supported on the empty mask and singletons, direct Möbius expansion.
    C=sum((-1)**v.bit_count() for v in sm)
    counts=[sum((-1)**(v.bit_count()-1) for v in sm if (v>>j)&1) for j in range(k)]
    extra=nr*r+sum(orders[j-2]*v for j,v in n.items() if j<=5)
    def value(pt):
        Tvals=[]
        for j,z in enumerate(pt):
            w=F(c)+5*d*(z-F(3,10))
            if U*centre[j]<cut*N:w+=f
            else:w+=5*e*(z-F(cut,U))
            Tvals.append(w)
        A=F(C)+F(extra+sum(w*n0 for w,n0 in zip(Tvals,counts)),1000)
        v=1-sum(max(F(0),1-z/S) for z in pt)
        return A,v
    labels=[zeta,208000]+([cut] if r else [])
    test=tuple(sum(U*y<limit*N for y in centre) for limit in labels)
    return (tuple(sm) if k>=3 else (),test),value
def moment(pts,A,v,depth):
    if depth>0:
        # Same edge tie convention; calculate the actual new coordinates directly.
        _,i,j=min((-sum((u-w)**2 for u,w in zip(pts[i],pts[j])),i,j) for i,j in combinations(range(len(pts)),2))
        middle=tuple((u+w)/2 for u,w in zip(pts[i],pts[j]))
        a=(A[i]+A[j])/2
        b=(v[i]+v[j])/2
        def at(p):
            return moment(pts[:p]+(middle,)+pts[p+1:],A[:p]+(a,)+A[p+1:],v[:p]+(b,)+v[p+1:],depth-1)
        return (at(i)+at(j))/2
    good=all(w>0 and (1-G)*w*w>=G for w in v)
    W=[1/(prod(t)*(G+(1-G)*z*z if good else G)) for t,z in zip(pts,v)]
    k=len(W)
    # Ordered moments via the three-index multiplicity, without the grouped formula.
    part=sum((6 if i==j==l else 2 if i==j or i==l or j==l else 1)*W[i]*A[j]*A[l]
        for i,j,l in product(range(k),repeat=3))
    return part/(k*(k+1)*(k+2))

def independent(row,depth,rec):
    T,a,u,I,c,d,e,f,r,*orders=row
    assert (T,a,u,I)==tuple(rec[z] for z in ('T','a','u','I')) and tuple(rec['weight'])==row[4:]
    assert (U-2*a)*10>U
    labels=[U-a-I-20,208000]+([U-2*a+u] if r else [])
    byk=[]
    for k in range(2,U//(U-2*a)+1):
        report=rec['pieces'][k-2]
        assert report['k']==k
        mine={}
        for V,H in cut_all(k,a,labels):
            key,val=book(row,V)
            assert key not in mine
            mine[key]=(V,fanvol(V,H),val)
        actual={}
        NT=0;vol=0;cost=0
        for _,sm,test,sl in h.pieces(k,a,labels):
            NT+=1
            key=(tuple(sorted(sm)),test)
            assert key in mine,(k,T,key,mine.keys())
            V,measure,val=mine[key]
            vset,tvol=actual.setdefault(key,(set(),0))
            for point in sl:vset.add(primitive(point))
            m=piecevol(sl)
            assert m>0
            actual[key]=(vset,tvol+m)
            vol+=m
            pts=tuple(map(ratio,sl))
            A,v=map(tuple,zip(*[val(t) for t in pts]))
            parent=h.evaluate(row,sm,test,k)
            assert all(parent(t)==(a0,v0) for t,a0,v0 in zip(pts,A,v))
            y=10**14*m*moment(pts,A,v,max(0,depth+2-k))
            cost+=-((-y.numerator)//y.denominator)
        assert set(mine)==set(actual)
        for key,(vset,tvol) in actual.items():
            assert mine[key][:2]==(vset,tvol)
        assert int(report['simplices'])==NT
        assert F(report['volume'])==vol
        assert report['cost_1e14']==cost
        byk.append(dict(k=k,chambers=len(mine),simplices=NT,vol=str(vol),fee=cost))
    assert len(byk)==len(rec['pieces'])
    R=F(sum(s['fee'] for s in byk),10**14)
    y=10**8*R/(1+R)
    b=-((-y.numerator)//y.denominator)
    assert F(rec['R'])==R and rec['b_upper_1e8']==b
    return dict(T=T,byk=byk,R=str(R),b_upper_1e8=b)
def main(depth=6):
    original=ROOT/'results'/f'target168_rough_high_{depth}.json'
    high=json.loads(original.read_bytes())
    assert high['depth']==depth and high['s']==S*U and F(high['gamma'])==G
    assert len(high['rows'])==len(h.ROWS)==12
    our=[]
    for row,old in zip(h.ROWS,high['rows']):
        val=independent(row,depth,old)
        print(val['T'],sum(q['chambers'] for q in val['byk']),sum(q['simplices'] for q in val['byk']),val['b_upper_1e8'],flush=True)
        our.append(val)
    files=[Path(__file__),original,Path(h.__file__),ROOT/'target168_rough_chamber.py']
    result=dict(scope=__doc__,depth=depth,rows=our,
        sha256={v.name:sha256(v.read_bytes()).hexdigest() for v in files})
    f=ROOT/'results'/f'target168_gateaudit_high_{depth}.json'
    f.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
if __name__=='__main__': main(int(sys.argv[1]) if len(sys.argv)>1 else 6)
