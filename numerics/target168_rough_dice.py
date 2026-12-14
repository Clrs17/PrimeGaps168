"""Rounding every retained micro-coordinate up to a multiple of 1/200000.
Precise discrete alternative to the continuous slice average. Same physical
prices and singular scaling as the other rough_*_2 certificates.
No additional analytic assumption, no change to the test.
See target168_rough_dice.md. Run without -O.
"""
from target168_rough_base import *
import target168_rough_base as base
from copy import copy

def counts(n,w,K):
    D=w*K
    # dp[s] counts throw totals s with faces 1 through D.
    dp=[1]
    for k in range(n):
        curr=[0]*(len(dp)+D)
        acc=0
        for i in range(1,len(curr)):
            if i<=len(dp):acc+=dp[i-1]
            if i>D:acc-=dp[i-1-D]
            curr[i]=acc
        dp=curr
        assert min(dp)==0 and sum(dp)==D**(k+1)
    wt=[sum(dp[i+1:i+K+1]) for i in range(0,n*D,K)]
    # Independent verification via the shifted binomial series.
    vals=[sum((-1)**j*comb(n,j)*comb(K*x-D*j,n) for j in range(x//w+1))
          for x in range(n*w+1)]
    assert [b-a for a,b in zip(vals,vals[1:])]==wt
    assert sum(wt)==D**n and min(wt)>=0
    return wt, D**n

def run(K=2):
    ctx.prec=160
    assert __debug__
    A=Witness("2")
    bk=out/'target168_rough_book.json'
    b=json.loads(bk.read_text())
    assert all(sha(here/f)==digest for f,digest in b['deps'].items())
    assert A.m==20 and A.J==1421 and A.w['T']==b['levels']
    assert b['unit']==10**12 and b['total_expanded']==447197513
    assert b['den_upper']==1000000000042
    wt,den=counts(36,A.m,K)
    G=A.gram(36,A.mu,A.E)
    # Only the full unpriced square may be compared with the rounded price.
    def replacement(n,w):
        assert (n,w)==(36,A.m)
        return [arb(t)/den for t in wt]
    results={}
    full=copy(A.w)
    for name,T in {'full':b['levels'],'uniform':b['subsets']['uniform']['levels']}.items():
        ix=[full['T'].index(t) for t in T]
        A.w['T']=T
        A.w['b']=[full['b'][i] for i in ix]+[full['b'][-1]]
        old=base.ih
        try:
            base.ih=replacement
            W,P=A.prices()
        finally:
            base.ih=old
        assert len(P)==29141 and len(wt)==720
        for j in (0,123,1276,1300,1312,1421):
            # direct row without polynomial reversal
            check=sum(arb(v)*P[20*j+i+1] for i,v in enumerate(wt))/den
            assert check.overlaps(W[j])
        val=36*A.h*sum(vecprod(W,G))
        net=bfloor(val)-b['den_upper']-b['total_expanded']
        assert net>0
        results[name]=dict(levels=T,num=rg(val),net=net)
        log(name,rg(val),net)
    data=dict(scope=__doc__,version=flint.__version__,precision=ctx.prec,
        unit=b['unit'],den_upper=b['den_upper'],cost=b['total_expanded'],
        faces=20*K,count_den=den,counts=wt,plans=results,
        deps=src([__file__,base.__file__,bk]+A.dep))
    (out/'target168_rough_dice.json').write_text(json.dumps(data,indent=1)+'\n')

if __name__=='__main__':run()
