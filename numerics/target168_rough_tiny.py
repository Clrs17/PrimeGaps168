"""Actual small-fragment subarrays of the modified 37-owner sieve.
Arb replay of the uniform exponential majorant, see target168_rough_tail.md.
"""
from target168_rough_base import *
from fractions import Fraction as Q
def tiny(k):
    A=Witness(k)
    u=Q(9,1000)
    n=45
    assert u*Q(5,6)**n<=Q(3,10**6)
    # Block values include the largest possible bottom b in that block.
    groups=[(1,1),(2,2),(3,n)]
    beta=14
    aux=arb(1)/500
    S=(A.J+37)*A.h
    base=json.loads((out/('target168_rough_base_'+k+'.json')).read_bytes())
    cap=arb(base['den'][1])/base['unit']
    rows=[]
    tot=arb(0)
    for l,h in groups:
        b0=u*Q(5,6)**l
        b=arb(b0.numerator)/b0.denominator
        stop=arb(beta).log()*b/beta
        def primitive(t):
            r=t.min(stop)
            return b*(1-(-beta*r/b).exp())/beta+(t-r)/beta
        f=[primitive(i*A.h) for i in range(A.N+1)]
        w=[(q-p)/A.h+aux for p,q in zip(f[:-1],f[1:])]
        assert min(w)>0
        q=sum(A.gram(37,w,A.theta))
        val=(h-l+1)*S/aux*(arb(9)*beta/5).exp()*q
        assert val>0
        log('group',l,h,b0,q,val)
        rows.append(dict(first=l,last=h,max_b=str(b0),upper_1e18=bceil(val,10**18)))
        tot+=val
    w=A.w
    C=arb(1000000-w['gamma'])/w['r_s']+arb(w['gamma'])/w['r_l']
    cost=tot+2*(37*S*cap*C*tot).sqrt()
    log('end',k,tot,C,cost)
    d=dict(scope=__doc__,precision=ctx.prec,version=flint.__version__,groups=rows,
           total_upper_1e18=bceil(tot,10**18),charge_upper_1e12=bceil(cost),
           deps=src([__file__,here/'target168_rough_base.py',out/('target168_rough_base_'+k+'.json')]+A.dep))
    (out/('target168_rough_tiny_'+k+'.json')).write_text(json.dumps(d,indent=1)+'\n')
if __name__=='__main__':
    ctx.prec=128
    for k in sys.argv[1:] or ['2']:tiny(k)
