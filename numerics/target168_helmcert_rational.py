"""Integer verification of the four unchanged physical upper tail rows.
Mathematical derivation: target168_helmcert_smalltail.md §§13.1–6.
No floating point enters the bounds. The ordinary coefficient arithmetic is
checked modulo enough pairwise coprime odd integers for unique signed recovery.
Build the helper from the release root with
gcc -O3 -march=native -fPIC -shared -std=c11 -Wall -Wextra -Werror \
 numerics/target168_helmcert_ntt.c -o numerics/runtime/ntt.so
Run python3 -Bu numerics/target168_helmcert_rational.py --all
Only the standard library and that helper are needed.
"""
from pathlib import Path
from fractions import Fraction as Q
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import factorial,gcd
from ctypes import CDLL,POINTER,c_uint,c_uint64,c_int
from time import monotonic
from random import Random
import os,json,argparse,re

if not __debug__: raise RuntimeError("assertions must be enabled")
folder=Path(__file__).resolve().parent
root=folder.parents[1]
private=folder/'runtime'
res=folder/'results'
wpath=res/'target168_rough_witness_2.json'
mpath=res/'target168_rough_mass.json'
bpath=res/'target168_rough_book.json'
fpath=folder/'reference/Target168RoughWitness.lean'
cpath=folder/'target168_helmcert_ntt.c'
clock=monotonic()
def note(*x): print(round(monotonic()-clock,2),*x,flush=True)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def digest_list(seq):
    return sha256(json.dumps(seq,separators=(',',':')).encode('ascii')).hexdigest()
def ceil(x):return -((-x.numerator)//x.denominator)
def scaled(x,n=12):return ceil(x*10**n)
def read(p):return json.loads(p.read_bytes())

J=1421
n=J+1
s=2**42
dy=2**80
u=2**108
R=dy*s*s
E=36*u*s*s
eta=Q(1,10**18)
delta=Q(1,2**106)
width=Q(1,5000)
gates=((235,34,178000),(165,29,191900),(90,28,212900),(45,28,235400))

def address():
    assert digest(wpath)=='238994f35bae9c1eafb4a3d1ec041b7515af8ead32f2bc5c60ec559a17cdeb87'
    assert digest(mpath)=='5d4782c8ec56c0ca325aea18b78d0d05200c529bfcca182e32b2f38ad9c1e8d1'
    witness=read(wpath)
    cap=read(mpath)
    assert (witness['m'],witness['J'],witness['cap'],witness['scale'],
            witness['op'],witness['X'],witness['step'])==(20,J,149900,s,2**28,262480,20)
    assert (witness['r_s'],witness['r_l'],witness['gamma'])==(208000,89000,4000)
    assert cap['denominator']==u and cap['terms']==40
    M=cap['U']
    assert len(M)==n and all(u//4<=a<=u for a in M) and M[:749]==[u]*749
    pp=witness['p0']
    theta=witness['theta']
    assert len(pp)==1 and len(pp[0])==9 and all(len(a)==n for a in pp[0])
    assert len(theta)==n and all(len(a)==9 for a in theta)
    price=witness['price']
    assert len(price)==1446 and all(p>0 for p in price)
    text=fpath.read_text('utf8')
    assert '10*a + ((s.toUTF8[16*i+j]?.getD 48).toNat - 48)' in text
    assert 'if j ≤ 1421 then read16 profiles (1422*l.val + j) else 0' in text
    assert 'if n ≤ 1421 then read16 weights (9*n + l.val) else 0' in text
    assert 'def priceNumerator (j : Fin 1446) := read16 prices j.val' in text
    for name,seq in (('profiles',sum(pp[0],[])),('weights',sum(theta,[])),('prices',price)):
        v,=re.findall('^private def '+name+r' : String := "(\d+)"$',text,re.M)
        assert len(v)==16*len(seq) and v.isascii()
        assert all(int(v[16*i:16*(i+1)])-10**15==k for i,k in enumerate(seq))
    return pp[0],list(map(list,zip(*theta,strict=True))),M,price

def upper_q(price):
    C=Q(996,208)+Q(4,89)
    v=[]
    for y in range(n):
        exact=20*(y+36)
        assert 0<exact<=29140
        if exact<=26248:
            v.append(dy)
        else:
            j=(exact-26249)//2
            assert 0<=j<len(price)
            v.append(ceil(max(1,(C*2**28/price[j])**2)*dy))
    assert v[:1277]==[dy]*1277
    return v

def erased(P,T,M):
    # Rows contain the physical 36 from erasure, before applying E.
    low=[a*b for a,b in zip(P[0],M,strict=True)]
    er=[]
    corr=[0]*n
    for l,q in enumerate(T):
        p=[a*b for a,b in zip(P[l],M,strict=True)]
        row=[]
        for y in range(n):
            a=q[y:]
            row.append(36*sum(x*y1 for x,y1 in zip(low,a)))
            corr[y]+=sum(x*y1 for x,y1 in zip(p,a))
        er.append(row)
    er[0]=[x+y for x,y in zip(er[0],corr,strict=True)]
    return er

def rate(i):
    assert 45<=i<=749
    x=2*i
    y=min(1499,2*i+2)
    t=Q(y-x,x+y)
    assert 0<t<=Q(1,91)
    lg=2*sum(t**(2*k+1)/(2*k+1) for k in range(9))+2*t**19/(1-t*t)
    return ceil(dy*lg)

def label_table(index):
    d,w,T=gates[index]
    m=J//d
    B=(J+m+w-1)//w+m+1
    W=T//(200*w)+1
    assert 0<W<B and m<=37
    rates=[rate(i) for i in range(d,750)]
    C=[0]*(B*n)
    C[0]=dy
    z=[1]
    # z[k] is the ordinary-power coefficient at total k + order*d.
    for order in range(1,m+1):
        top=J-order*d
        a=[0]*(top+1)
        for k,r in enumerate(rates[:top+1]):
            for i,c in enumerate(z[:top+1-k]):
                a[i+k]+=r*c
        z=a
        den=factorial(order)*dy**(order-1)
        for i,c in enumerate(z):
            j=order*d+i
            g=(j+order+w-1)//w
            assert g<B and w*g<=j+w*(j//d)
            C[B*j+g]+= -(-c//den)
    for i in range(B,len(C)): C[i]+=C[i-B]
    assert all(v>=0 for v in C)
    for j in range(n):
        assert C[B*j]==dy
        assert all(w*g<=j+w*(j//d) for g in range(B) if C[B*j+g])
    return B,W,C

def prefix(B,W,C,q):
    Z=[]
    run=[0]*B
    for j in range(n):
        v=0
        for g in range(B-1,0,-1):
            v+=C[B*j+g];run[g]+=v
        Z.append(run.copy())
    return [Z[J-y][max(1,W-g)]*q[y] for y in range(n) for g in range(B)]

def envelope(P,T,V,B,C,Z):
    a=[sum(C[B*j:B*j+B]) for j in range(n)]
    L=max(sum(p*p*w for p,w in zip(v,a,strict=True)) for v in P)
    theta=max(abs(k) for v in T for k in v)
    e=max(abs(k) for v in V for k in v)
    z=max(Z)
    bounds=[81*theta**2*37*L**37,81*e**2*36*L**36,81*e**2*36*L**36*z]
    return dict(max_l1=L,max_T=theta,max_E=e,max_Zq=z,bounds=bounds)

def moduli(N,count):
    assert N>=2 and not N&(N-1)
    m=2**61+1
    prod=1
    found=0
    while found<count:
        m-=N
        assert m>=2**60 and m%2==1
        if pow(2,m-1,m)!=1 or gcd(m,prod)!=1:continue
        for g in range(2,40):
            a=pow(g,(m-1)//N,m)
            if pow(a,N//2,m)==m-1:
                prod*=m
                found+=1
                yield (m,a,pow(a,-1,m),pow(N,-1,m))
                break

class Kernel:
    def __init__(self,n,B,W,P,T,e,C,Z):
        lib=CDLL(str(private/'ntt.so'))
        self.k=lib.helmcert_residues
        self.k.restype=c_int
        self.k.argtypes=[c_uint]*4+[c_uint64]*4+[POINTER(c_uint64)]*6
        N=1<<(2*n*B-1).bit_length()
        self.N=N
        self.dims=(n,B,W,N)
        self.arrays=(sum(P,[]),sum(T,[]),sum(e,[]),C,Z)
        assert tuple(map(len,self.arrays))==(9*n,9*n,9*n,n*B,n*B)
    def calc(self,ring):
        m=ring[0]
        arrays=[(c_uint64*len(A))(*(a%m for a in A)) for A in self.arrays]
        out=(c_uint64*3)()
        rc=self.k(*self.dims,*ring,*arrays,out)
        assert rc==0 and all(0<=t<m for t in out)
        return list(out)

def test():
    rng=Random(16801421)
    for n0,B,W in ((5,6,2),(11,7,5),(13,5,3)):
        L=n0*B
        P,T,e=[[[rng.randrange(-999,1000) for _ in range(n0)] for _ in range(9)]
               for _ in range(3)]
        C,Z=[[rng.randrange(2000) for _ in range(L)] for _ in range(2)]
        def axis(l,t):return [C[i]*P[l][i//B]*P[t][i//B] for i in range(L)]
        def mul(a,b):return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(L)]
        H=axis(0,0)
        D=[1]+[0]*(L-1)
        for _ in range(34):D=mul(D,H)
        ans=[0,0,0]
        for k,offset,coef in ((36,1,e),(37,0,T)):
            for a in range(9):
                for b in range(9):
                    X=mul(axis(a,b),H)
                    Y=mul(axis(a,0),axis(b,0))
                    G=mul([u1+(k-1)*v for u1,v in zip(X,Y,strict=True)],D)
                    for i,g in enumerate(G):
                        y,grade=divmod(i,B)
                        z=g*coef[a][y]*coef[b][y]
                        if grade>=W:ans[offset]+=z
                        if k==36:ans[2]+=z*Z[i]
            D=mul(D,H)
        K=Kernel(n0,B,W,P,T,e,C,Z)
        for ring in moduli(K.N,5): assert K.calc(ring)==[t%ring[0] for t in ans]
    note('self-check passed')

def reconstruct(rings,vals,bounds):
    x=[0]*3
    m=1
    for ring,y in zip(rings[:-1],vals[:-1],strict=True):
        a=ring[0]
        inv=pow(m,-1,a)
        x=[t+((u0-t)*inv%a)*m for t,u0 in zip(x,y,strict=True)]
        m*=a
    assert m>2*max(bounds)
    x=[t if 2*t<m else t-m for t in x]
    for u0,b in zip(x,bounds,strict=True):assert 0<u0<=b
    for ring,y in zip(rings,vals,strict=True):
        assert [t%ring[0] for t in x]==y
    return x,m

def run_row(index,dataset,workers,quick):
    P,T,e,q=dataset
    B,W,C=label_table(index)
    Z=prefix(B,W,C,q)
    cap=envelope(P,T,e,B,C,Z)
    K=Kernel(n,B,W,P,T,e,C,Z)
    count=((2*max(cap['bounds'])).bit_length()+59)//60+1
    rings=list(moduli(K.N,count))
    note('assembled',index,'B',B,'W',W,'ntt',K.N,'crt',count,'workers',workers)
    if quick:rings=rings[:workers]
    vals=[]
    with ThreadPoolExecutor(max_workers=workers) as ex:
        for v in ex.map(K.calc,rings):
            vals.append(v)
            if len(vals)%8==0 or len(vals)==len(rings):
                note('row',index,'residues',len(vals),'/',len(rings))
    if quick:
        note('sample',index,rings[0],vals[0])
        return
    x,m=reconstruct(rings,vals,cap['bounds'])
    den=[s*s*R**37,5000*E**2*R**36,5000**2*E**2*R**36*dy**2]
    valsQ=[Q(x[0],den[0]),Q(36*x[1],den[1]),Q(36*x[2],den[2])]
    book=read(bpath)
    assert book['unit']==10**12
    D=Q(book['den_upper'],book['unit'])
    err=(1+1/eta)*width*(1422*width*10**14)*1422*4*delta**2*37*D
    totals=valsQ.copy()
    totals[2]=(1+eta)*valsQ[2]+err
    ticks=list(map(scaled,totals))
    expected=[book['cuts'][index][k] for k in ('I','J','K')]
    note('receipt',index,'ticks',ticks,'book',expected)
    assert all(x<=y for x,y in zip(ticks,expected,strict=True))
    details=dict(scope=__doc__,index=index,gates=gates[index],n=n,B=B,W=W,
                s=s,dy=dy,u=u,R=R,E=E,eta=str(eta),delta=str(delta),
                deps={path.relative_to(root).as_posix():digest(path)
                      for path in (wpath,mpath,fpath,bpath,Path(__file__).resolve(),cpath)},
                C_sha256=digest_list(C),Zq_sha256=digest_list(Z),
                column_sha256=digest_list(e),thresholds=cap,
                transform=K.N,rings=rings,residues=vals,modulus=m,raw=x,
                denominator=den,multiplier=[1,36,36],D_upper=str(D),
                K_additive_error=str(err),rounded_1e12=ticks,original_1e12=expected,
                rounded_1e24=[scaled(t,24) for t in totals])
    output=res/f'target168_helmcert_rational_{index}.json'
    output.write_text(json.dumps(details,indent=1)+'\n',encoding='utf8',newline='\n')
    note('saved',output.name,digest(output))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--all',action='store_true')
    ap.add_argument('--quick',action='store_true')
    ap.add_argument('--workers',type=int,default=4)
    ap.add_argument('rows',nargs='*',type=int)
    args=ap.parse_args()
    assert 1<=args.workers<=6
    test()
    selected=range(4) if args.all else args.rows
    if not selected:return
    P,T,M,price=address()
    q=upper_q(price)
    e=erased(P,T,M)
    note('actual witness and columns checked')
    for i in selected:run_row(i,(P,T,e,q),args.workers,args.quick)

if __name__=='__main__':main()

