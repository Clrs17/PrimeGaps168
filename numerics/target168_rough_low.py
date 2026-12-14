"""Rational one-sided simplex bound for the five low thresholds.
See target168_rough_low.md. Standard library only, no floating arithmetic
in the checked costs. Does not certify the analytic distribution hypotheses.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial, prod
from functools import lru_cache
from itertools import combinations
import hashlib,json,sys
T=10**6
DATA=[(526000,404350,341500,36,183),(527000,408350,345500,61,319),
      (528000,412350,349500,80,429),(529000,416380,352000,95,521),
      (529680,419650,365000,106,591)]
def ceil(q):
    return -((-q.numerator)//q.denominator)
def compute(row,depth,s=Q(208,1000),gamma=Q(4,1000),baseline=False):
    t,a,I,c,b=row
    a=Q(a,T);I=Q(I,T);delta=5*a-2
    alpha=Q(c,100);beta=Q(b,100)
    # h(D)=alpha+beta*(sum(D)-3/5)/delta
    # coefficient b/1000 for sum (x_i+x_j+3*x_k-1)*2/delta.
    lam=1-2*a
    assert 0<delta and a<Q(3,7) and 1-a-I-Q(2,10**5)>a/2
    assert 2*lam>s and 0<gamma<1
    vmin=Q(1)
    @lru_cache(None)
    def density(z):
        nonlocal vmin
        assert min(z)>=lam and sum(z)==1 and max(z)<=a
        v=1-sum(max(0,1-q/s) for q in z)
        assert v>0 and (1-gamma)*v*v>gamma
        vmin=min(vmin,v)
        return 1/(prod(z)*(gamma+(1-gamma)*v*v))
    def upper(points,n,n4):
        # Probability expectation on this simplex. Each split halves the volume.
        if n>0:
            i,j=max(combinations(range(len(points)),2),key=lambda pr:sum(
                (x-y)**2 for x,y in zip(points[pr[0]],points[pr[1]])))
            z=tuple((x+y)/2 for x,y in zip(points[i],points[j]))
            a1,a2=list(points),list(points)
            a1[i]=z;a2[j]=z
            return (upper(a1,n-1,n4)+upper(a2,n-1,n4))/2
        m=len(points)
        w=[density(z) for z in points]
        if not n4:return sum(w)/m
        h=[alpha+beta*(sum(z[:3])-Q(3,5))/delta for z in points]
        # E[(sum w_i r_i)*(sum h_i r_i)^2], r Dirichlet(1,...,1)
        if baseline:return max(w)*(sum(h)**2+sum(z*z for z in h))/(m*(m+1))
        num=(sum(h)**2+sum(z*z for z in h))*sum(w)
        num+=2*sum(h)*sum(x*y for x,y in zip(w,h))+2*sum(x*y*y for x,y in zip(w,h))
        return num/(m*(m+1)*(m+2))
    v4=[];q5=[];neg=[]
    for k in range(4):
        t3=[a/2 + (delta if k==i else 0) - (delta/2 if k!=3 else 0) for i in range(3)]
        v4.append(tuple(t3+[1-sum(t3)]))
    for k in range(5):
        t=[a/2-(delta/2 if k==i else 0) for i in range(5)]
        q5.append(tuple(t))
        neg.append(tuple(t) if k else (a/2+delta/6,)+(a/2-delta/6,)*4)
    q4=delta**3/(2*6*factorial(3))*upper(v4,depth,True)
    q5=(delta/2)**4/(24*factorial(5))*(upper(q5,depth,False)+Q(5,3)*upper(neg,depth,False))*(10*alpha-24)**2
    q=q4+q5
    return dict(T=row[0],a=str(a),I=str(I),s=str(s),gamma=str(gamma),
                alpha=str(alpha),beta=str(beta),min_v=str(vmin),
                four_upper_1e12=ceil(10**12*q4),five_upper_1e12=ceil(10**12*q5),
                R_upper_1e12=ceil(10**12*q),b_upper_1e8=ceil(10**8*q/(1+q)))
def run(d):
    rows=[compute(r,d) for r in DATA]
    doc=dict(scope=__doc__,depth=d,sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),rows=rows)
    p=Path(__file__).with_name('results')/('target168_rough_low_'+str(d)+'.json')
    p.write_text(json.dumps(doc,indent=2)+'\n')
    print(d,[(r['T'],r['four_upper_1e12'],r['five_upper_1e12'],r['b_upper_1e8']) for r in rows],flush=True)
if __name__=='__main__':
    for d in sys.argv[1:] or ['6']:run(int(d))
