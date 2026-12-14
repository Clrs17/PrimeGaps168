"""Rational upper bounds on the high rough integrals up to T=.537.
See target168_rough_high.md and target168_rough_chamber.py.
Uses no LP solver or approximate integration at replay."""
from target168_rough_chamber import *
import hashlib
ROWS=[
(530000, 420450, 128800, 355600, 414, -46, -470, -418, 1576, -4, -4222, 0, 0),
(530350, 421840, 128000, 356500, 425, -42, -424, -424, 1528, -19, -4080, 0, 0),
(530700, 423260, 127000, 357740, 430, -36, -374, -424, 1478, -34, -3931, 0, 0),
(531000, 424480, 126000, 359000, 431, -28, -327, -419, 1429, -44, -3798, 0, 0),
(531500, 426650, 125000, 360600, 426, -5, -253, -396, 1334, -60, -3535, 0, 0),
(532000, 428660, 123950, 362400, 419, 50, -205, -352, 1213, -55, -3204, 0, 0),
(532500, 430570, 122700, 364000, 412, 141, -187, -286, 1060, -21, -2829, -2558, 0),
(533000, 432580, 121100, 366000, 408, 298, -200, -173, 811, 30, -2150, -1769, 0),
(534000, 436620, 118400, 369500, 430, 522, -256, -18, 427, 114, -1160, -678, 0),
(535000, 440620, 115740, 373000, 370, 434, 0, 0, 0, 214, -464, 394, 0),
(536000, 444600, 113000, 376800, 384, 423, 0, 0, 0, 179, -405, 464, 0),
(537000, 448580, 110200, 380000, 398, 419, 0, 0, 0, 145, -367, 548, -1415),
]
S=208000
G=Q(4,1000)
def up(a):return -((-a.numerator)//a.denominator)
@lru_cache(None)
def incidence(k,sm,qz,qcut):
    # ordered coordinates, a single D counted once
    allm=(1<<k)-1
    small=set(sm)
    C=sum((-1)**y.bit_count() for y in small)
    single=[sum((-1)**(y.bit_count()-1) for y in small if y>>j&1) for j in range(k)]
    counts=Counter()
    for r in small:
        D=allm^r
        if any(i<qz and D^(1<<i) in small for i in bits(D)):
            assert all(D^(1<<i) in small for i in bits(D))
            counts[D.bit_count()]+=1
    R=0
    if qcut:
        for u in small:
           for v in small:
              if not (0<u<v) or u&v:continue
              w=allm^u^v
              if w<=v or w not in small:continue
              if any(m.bit_count()==1 and m<(1<<qcut) for m in (u,v,w)):R+=1
    return C,single,counts,R
def evaluate(row,small,count,k):
    T,a,u,I,c,d,e,f,r,*orders=row
    cut=U-2*a+u
    qz,qs,qcut=count if r else (*count,0)
    if k==2:C,single,n,R=0,[1,0],Counter(),0
    else:C,single,n,R=incidence(k,tuple(small),qz,qcut)
    def value(t):
        val=1000*C+R*r+sum(orders[j-2]*m for j,m in n.items() if j<=5)
        for i,coeff in enumerate(single):
            if coeff:
                x=t[i];v=c+d*5*(x-Q(3,10))
                if i<qcut:v+=f
                else:v+=e*5*(x-Q(cut,U))
                val+=coeff*v
        v=1-qs+sum(t[:qs])*U/S if qs else Q(1)
        return val/Q(1000),v
    return value
def upper(t,A,v,n):
    k=len(t)
    if n:
        i,j=max(combinations(range(k),2),key=lambda ij:sum((t[ij[0]][l]-t[ij[1]][l])**2 for l in range(k)))
        m=tuple((a+b)/2 for a,b in zip(t[i],t[j]))
        h=(A[i]+A[j])/2
        w=(v[i]+v[j])/2
        def half(p):
           return upper(t[:p]+[m]+t[p+1:],A[:p]+[h]+A[p+1:],v[:p]+[w]+v[p+1:],n-1)
        return (half(i)+half(j))/2
    # v is a LOWER bound; all terms involving two small primes are nonnegative.
    if min(v)>0 and (1-G)*min(v)**2>=G:
        W=[1/(prod(x)*(G+(1-G)*u*u)) for x,u in zip(t,v)]
    else:W=[1/(prod(x)*G) for x in t]
    h=sum(A)
    num=(h*h+sum(x*x for x in A))*sum(W)+2*h*sum(x*w for x,w in zip(A,W))+2*sum(x*x*w for x,w in zip(A,W))
    return num/(k*(k+1)*(k+2))
def pieces(k,a,labels):
    if k==2:
       l=U-2*a
       q=sorted(set([l,a]+[x for x in labels if l<x<a]))
       for x,y in zip(q,q[1:]):
          rank=tuple(int(y<=v) for v in labels)
          yield 0,[],rank,[(x,U-x),(y,U-y)]
    else:
       yield from ((j,s,q,t) for j,s,q,poly in chambers(k,a,labels) for t in trians(poly,k))
def bound(row,depth):
    T,a,u,I,c,d,e,f,r,*orders=row
    lam=U-2*a;cut=lam+u;zeta=U-a-I-20
    assert 0<lam and 3*lam>S and lam<zeta<2*lam and a<450000
    assert (r!=0 and cut<=2*lam) or r==e==f==0
    labels=[zeta,S]+([cut] if r else [])
    result=[]
    for k in range(2,min(9,U//lam)+1):
        n=0;cost=0;vol=Q(0)
        for index,sm,q,z in pieces(k,a,labels):
            volume0=volume(z)
            assert volume0>0
            vol+=volume0
            points=[tuple(Q(v,sum(x)) for v in x) for x in z]
            val=evaluate(row,sm,q,k)
            A,v=map(list,zip(*(val(p) for p in points)))
            val=upper(points,A,v,max(0,depth+2-k))
            cost+=up(10**14*volume0*val)
            n+=1
        result.append(dict(k=k,simplices=n,volume=str(vol),cost_1e14=cost))
    R=Q(sum(v['cost_1e14'] for v in result),10**14)
    return dict(T=T,a=a,u=u,I=I,weight=row[4:],pieces=result,R=str(R),b_upper_1e8=up(R*10**8/(1+R)))
def main(n):
    q=[]
    for row in ROWS:
        d=bound(row,n);q.append(d)
        print('done',n,row[0],d['b_upper_1e8'],[p['cost_1e14'] for p in d['pieces']],flush=True)
        names=['target168_rough_high.py','target168_rough_chamber.py','target168_wide_classes.py','results/target168_wide_classes.json']
        data=dict(scope=__doc__,depth=n,s=S,gamma=str(G),rows=q,source={k:hashlib.sha256((ROOT/k).read_bytes()).hexdigest() for k in names})
        (ROOT/'results'/('target168_rough_high_'+str(n)+'.json')).write_text(json.dumps(data,indent=1)+'\n')
if __name__=='__main__':
    for d in sys.argv[1:] or ['4']:main(int(d))
