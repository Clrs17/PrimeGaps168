"""Classify the no-middle squarefree rough sets in target168_wide_combinatorics.md.
LP search locates the chamber. All excluded branches carry rational dual witnesses;
the exact witness verifier does not need the optimisation solver.
"""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json

def data(k):
    full=(1<<k)-1
    def tail(j):return [(j>>i).bit_count() for i in range(k)]
    def le(z,y):return all(a<=b for a,b in zip(tail(z),tail(y)))
    down=[{z for z in range(full+1) if le(z,y)} for y in range(full+1)]
    up=[{full^z for z in down[full^y]} for y in range(full+1)]
    return full,down,up
def rows(k,C):
    for i in range(k-1):
        yield [int(j==i)-int(j==i+1) for j in range(k)]+[0],0
    yield [-1]+[0]*(k-1)+[-2],-1
    for s in C:
        yield [(s>>j)&1 for j in range(k)]+[-1],0

def optimum(k,C):
    from scipy.optimize import linprog
    m=list(rows(k,C));a=[r for r,b in m]; b=[b for r,b in m]
    sol=linprog([0]*k+[1],a,b,[[1]*k+[0]],[1],bounds=[(None,None)]*(k+1))
    assert sol.success
    def rat(x):return F(float(x)).limit_denominator(10**7)
    x=list(map(rat,sol.x))
    dual={i:rat(-v) for i,v in enumerate(sol.ineqlin.marginals) if v < -1e-8}
    y=rat(sol.eqlin.marginals[0])
    assert check(k,C,x,dual,y)
    return x,dual,y

def check(k,C,x,dual,y):
    m=list(rows(k,C))
    assert sum(x[:k])==1 and all(sum(z*t for z,t in zip(r,x))<=b for r,b in m)
    assert all(v>=0 for v in dual.values())
    assert all(sum(v*m[i][0][j] for i,v in dual.items())==(y if j<k else -1) for j in range(k+1))
    assert y-sum(v*m[i][1] for i,v in dual.items())==x[-1]
    return True

def solve(k):
    full,down,up=data(k)
    def run(small,chosen):
        large={full^z for z in small}
        assert not large&small
        x,v,y=optimum(k,chosen)
        result=dict(w=list(map(str,x)),u={i:str(j) for i,j in v.items()},y=str(y))
        if x[-1]>=F(9,20):return result
        free=set(range(full+1))-small-large
        if not free:
            result['counts']=counts(k,small)
            return result
        def priority(z):return min(len(down[z]&free),len(up[z]&free)),len((down[z]|up[z])&free),-z
        z=max(free,key=priority)
        result['branch']=z
        result['next']=[run(small|down[t],chosen+[t]) for t in (z,z^full)]
        return result
    return run(down[1<<(k-1)],[1<<(k-1)])
def counts(k,small):
    full=(1<<k)-1
    atoms=[1<<i for i in range(k)]
    C=sum((-1)**s.bit_count() for s in small)
    def R(i):
        x=full^i
        return sum(1 for a in small for b in small if 0<a<b and not a&b and not i&(a|b) and
          (c:=x^a^b)>b and all((z|i) in small for z in (a,b,c)))
    r=R(0)
    star=[R(i) for i in atoms]
    U=[ids for ids in combinations(range(k),3) if full^sum(atoms[i] for i in ids) in small
       and all((atoms[i]+atoms[j]) in small for i,j in combinations(ids,2))]
    null=[i for i in range(k) if all((z|atoms[i]) in small for z in small)]
    return dict(C=C,R=r,star=star,U=U,null=null,G=C+2*r-6*len(U)-6*sum(star),
      maximal=[''.join(str(i+1) for i in range(k) if z>>i&1) for z in sorted(small) if
            all((z|i) not in small for i in atoms if not z&i)])
def verify(k,tree):
    full,down,_=data(k)
    def replay(node,small,chosen):
        large={full^z for z in small}
        assert not small&large
        x=list(map(F,node['w']))
        check(k,chosen,x,{int(i):F(v) for i,v in node['u'].items()},F(node['y']))
        if x[-1]>=F(9,20):return 0
        if len(small)==1<<(k-1):
            c=counts(k,small)
            assert json.loads(json.dumps(c))==node['counts']
            print(k,node['w'][-1],','.join(node['w'][:-1]),c['C'],c['R'],''.join(map(str,c['star'])),
              len(c['U']),c['null'],c['G'],' '.join(c['maximal']))
            return 1
        z=node['branch']
        assert z not in (small|large) and 0<z<full and len(node['next'])==2
        return sum(replay(ch,small|down[t],chosen+[t]) for t,ch in zip((z,z^full),node['next']))
    return replay(tree,down[1<<(k-1)],[1<<(k-1)])
if __name__=='__main__':
    import sys
    out=Path(__file__).parent/'results'/'target168_wide_classes.json'
    if '--verify' not in sys.argv:
        out.write_text(json.dumps({k:solve(k) for k in range(3,10)},indent=1)+'\n')
    data0=json.loads(out.read_text())
    print('k amin witness C R stars U null residual maximal')
    print('total',sum(verify(k,data0[str(k)]) for k in range(3,10)))
