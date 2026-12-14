"""One-sided primary 37-owner integral with no auxiliary tail cuts yet.
See target168_rough_base.md. Replay uses python-flint Arb plus exact integers.
In particular none of the pilot floating point scores is read."""
import json,sys,time,hashlib
from pathlib import Path
from math import comb,factorial
from flint import arb,arb_poly,ctx
import flint
here=Path(__file__).resolve().parent
out=here/'results'
start=time.monotonic()
def log(*v):print('%.2f'%(time.monotonic()-start),*v,flush=True)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def src(path):return {str(Path(p).name):sha(Path(p)) for p in path}
def vecprod(*v):return [prod(t) for t in zip(*v,strict=True)]
def prod(v):
    a=1
    for z in v:a*=z
    return a
def cutpower(p,k,n):
    assert k>0
    if k==1:return p
    q=cutpower(p,k//2,n)
    q=(q*q).truncate(n)
    if k%2:q=(q*p).truncate(n)
    return q
def bfloor(a,n=10**12):
    z=(n*a).lower().floor().unique_fmpz()
    assert z is not None
    return int(z)
def bceil(a,n=10**12):return -bfloor(-a,n)
def rg(a):return [bfloor(a),bceil(a)]
def ih(n,w):
    den=factorial(n)*w**n
    p=[sum((-1)**j*comb(n,j)*(x-w*j)**n for j in range(x//w+1)) for x in range(n*w+1)]
    wt=[v-u for v,u in zip(p[1:],p[:-1])]
    assert sum(wt)==den and all(v>0 for v in wt)
    return [arb(v)/den for v in wt]
class Witness:
    def __init__(self,k):
        path=out/('target168_rough_witness_'+k+'.json')
        self.dep=[path]+[out/('target168_rough_'+s+'.json') for s in ['low_8','high_6']]
        w=json.loads(path.read_bytes())
        costs=sum((json.loads(p.read_bytes())['rows'] for p in self.dep[1:]),[])
        assert w['b']==[0]+[q['b_upper_1e8'] for q in costs]+[76300000]
        assert w['T']==[524960]+[q['T'] for q in costs]
        assert [w[x] for x in ('m','J','X','cap','r_s','r_l','r_inner','gamma','step')]==[
           20,1421,262480,149900,208000,89000,237000,4000,20]
        self.w=w
        self.m=w['m'];self.N=w['J']+1;self.J=w['J'];self.c=w['cap']; self.h=arb(self.m)/10**5
        S=(self.J+37)*10*self.m
        assert S==291600 and w['r_s']+S<500000 and w['r_inner']+w['X']<500000
        assert S<2*self.c
        self.P=[[[arb(x)/w['scale'] for x in r] for r in a] for a in w['p0']]
        self.F=len(self.P);self.L=len(self.P[0]);self.K=self.F*self.L
        assert all(len(a)==self.L and all(len(r)==self.N for r in a) for a in self.P)
        self.theta=[[arb(x)/w['scale'] for x in r] for r in zip(*w['theta'],strict=True)]
        assert len(self.theta)==self.K and all(len(r)==self.N for r in self.theta)
        self.mu=self.capped()
        self.E=self.erase()
    def capped(self):
        z=[]
        for j in range(self.N+1):
            a=10*self.m*j
            if a<=self.c:z.append(arb(a))
            else:z.append(arb(2*a-self.c)-a*(arb(a)/self.c).log())
        r=[(v-u)/(10*self.m) for v,u in zip(z[1:],z[:-1])]
        assert min(r)>0
        return r
    def erase(self):
        e=[]
        for i,B in enumerate(self.P):
           mu=[arb_poly(vecprod(row,self.mu)) for row in B]
           inv=[arb_poly(v[::-1]) for v in self.theta[i*self.L:(i+1)*self.L]]
           adjust=sum((u*v for u,v in zip(mu,inv)),arb_poly())*(arb(1)/36)
           for j,p in enumerate(inv):
               q=p*mu[0]
               if j==0:q+=adjust
               e.append([q[self.J-t] for t in range(self.N)])
        return e
    def prices(self):
        w=self.w
        b,T=w['b'],w['T']
        assert all(y>=x for x,y in zip(b,b[1:])) and all(y>x for x,y in zip(T,T[1:]))
        X=w['X'];step=w['step'];prices=w['price'];op=w['op']
        S=(self.J+36)*self.m
        assert (S*10-X+step-1)//step==len(prices)
        assert min(prices)>0 and all(y<=x for x,y in zip(prices,prices[1:]))
        C=arb(1000000-w['gamma'])/w['r_s']+arb(w['gamma'])/w['r_l']
        def col(u):
            pos=max(0,(u-X)//step)
            return prices[pos] if pos<len(prices) else 0
        def gain(y):
            if y>X:return -C*op/prices[(y-X-1)//step]
            terms=sum((b[l+1]-b[l])*col(t-y) for l,t in enumerate(T))
            return arb(1)/(1+arb(terms)/(10**8*op))
        P=[gain(10*y) for y in range(S+1)]
        # Average each monotone step over the 36 ordered independent uniform
        # offsets; the true nonincreasing density makes these prices a lower bound.
        mass=ih(36,self.m)
        cv=arb_poly(P)*arb_poly(mass[::-1])
        return [cv[self.m*j+len(mass)] for j in range(self.N)],P
    def gram(self,k,weight,V):
        total=[arb(0) for _ in range(self.N)]
        for i,A in enumerate(self.P):
          for j in range(i+1):
            B=self.P[j]
            L=[arb_poly(vecprod(q,B[0],weight)) for q in A]
            R=L if i==j else [arb_poly(vecprod(A[0],q,weight)) for q in B]
            D=cutpower(L[0],k-2,self.N)
            for s in range(self.L):
             for t in range(self.L if i!=j else s+1):
                a=i*self.L+s;b=j*self.L+t
                q=arb_poly(vecprod(A[s],B[t],weight))
                terms=((q*L[0]+(L[s]*R[t])*(k-1)).truncate(self.N)*D).truncate(self.N)
                v=1 if a==b else 2
                for r,(p,u) in enumerate(zip(V[a],V[b],strict=True)):total[r]+=v*p*u*terms[r]
        return total
def base(k):
    A=Witness(k)
    log('erasure',k)
    w,_=A.prices()
    log('price',k)
    denom=sum(A.gram(37,A.mu,A.theta))
    log('base',k,denom)
    numer=36*A.h*sum(vecprod(w,A.gram(36,A.mu,A.E)))
    assert denom>0
    log('main',k,numer,numer/denom)
    d=dict(scope=__doc__,precision=ctx.prec,version=flint.__version__,unit=10**12,den=rg(denom),num=rg(numer),ratio=rg(numer/denom),
        difference=rg(numer-denom),deps=src([__file__]+A.dep))
    path=out/('target168_rough_base_'+k+'.json')
    path.write_text(json.dumps(d,indent=1)+'\n')
if __name__=='__main__':
    ctx.prec=160
    for k in sys.argv[1:] or ['2']:base(k)
