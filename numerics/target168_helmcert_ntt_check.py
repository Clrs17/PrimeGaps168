"""Independent flint residue test for target168_helmcert_smalltail.md §13.
Rebuild C and e by integer polynomials. Check the three raw signed
integers against an extra 61-bit modulus by univariate nmod_poly.
Check the primitive root, range and reconstruction conditions on the
stored 440 groups without any dependence on primality.
"""
from pathlib import Path, PurePosixPath
from fractions import Fraction
from math import gcd, factorial, ceil, prod
from hashlib import sha256
from flint import fmpz_poly, nmod_poly
import csv,json,sys,time
if not __debug__:raise RuntimeError('assertions must be enabled')
here=Path(__file__).resolve().parent
root=here.parents[1]
path=here/'results'
def archived(key, expected):
    parts=PurePosixPath(key).parts
    if len(parts)>=3 and parts[0]=='research' and parts[1] in ('dhl37','dhl38'):
        candidate=here.joinpath(*parts[2:])
    elif parts and parts[0]=='formal':
        candidate=here/'reference'/parts[-1]
    else:
        candidate=root/key
    candidate=candidate.resolve(strict=True)
    actual=sha(candidate)
    if actual!=expected:
        suffix=PurePosixPath(*parts[2:]).as_posix() if len(parts)>=3 else ''
        with (here/'PROVENANCE.tsv').open(encoding='utf-8',newline='') as source:
            rows=list(csv.DictReader(source,delimiter='	'))
        adapted=False
        for row in rows:
            origin=PurePosixPath(row['origin']).parts
            if (len(origin)>=3 and origin[0]=='research' and origin[1] in ('dhl37','dhl38')
                    and PurePosixPath(*origin[2:]).as_posix()==suffix
                    and row['origin_sha256']==expected and row['release_sha256']==actual
                    and row['status']=='release-path-adaptation'):
                adapted=True
                break
        assert adapted,(key,actual,expected)
    return candidate
def new_copy(p):
    out=here/'replayed'
    out.mkdir(exist_ok=True)
    return out/p.name
mod=2**61-1
elapsed=time.monotonic()
def digest(seq):return sha256(json.dumps(seq,separators=(',',':')).encode('ascii')).hexdigest()
def load(s):return json.loads((path/f'target168_{s}.json').read_bytes())
def sha(p):return sha256(p.read_bytes()).hexdigest()
actual=load('rough_witness_2')
top=load('rough_mass')
book=load('rough_book')
P=actual['p0'][0]
T=list(map(list,zip(*actual['theta'],strict=True)))
U=top['U']
Q=2**80
N=1422
def build():
    mu=[fmpz_poly([x*u for x,u in zip(p,U,strict=True)]) for p in P]
    tv=[fmpz_poly(t[::-1]) for t in T]
    extra=sum(a.mul_low(t,N) for a,t in zip(mu,tv,strict=True))
    ep=[mu[0].mul_low(t,N)*36 for t in tv]
    ep[0]+=extra
    return [[int(a[N-j-1]) for j in range(N)] for a in ep]
E=build()

def rate_up(j):
    a,b=2*j,min(1499,2*j+2)
    x,y=b-a,b+a
    f=factorial(17)
    t=y*y-x*x
    v=sum(x**i*y**(17-i)*(f//i) for i in range(1,18,2))
    return -(-(2*Q*(v*t+x**19*f))//(f*t*y**17))
def cpoly(D,B,w):
    A=fmpz_poly([0 if not D<=j<=749 else rate_up(j) for j in range(N)])
    C=[[0]*B for _ in range(N)]
    G=fmpz_poly([1])
    for k in range(1+1421//D):
        if k:G=G.mul_low(A,N)
        den=factorial(k)*Q**k
        for r in range(N):
            v=-(-(int(G[r])*Q)//den)
            if not v:continue
            assert D*k<=r
            g=(r+k+w-1)//w
            assert g<B and w*g<=r+w*k
            C[r][g]+=v
    for j in range(1,N):
        C[j]=[x+y for x,y in zip(C[j-1],C[j],strict=True)]
    return C
def makeZ(C,W):
    price=actual['price']
    diffs=[(a-b if a>=b else 0) for a,b in zip(price,price[1:])]+[max(0,price[-1]-1)+1]
    assert price==[sum(diffs[i:]) for i in range(len(price))]
    V=Fraction(996000,208000)+Fraction(4000,89000)
    B=len(C[0])
    z=[0]*B
    rows=[]
    for j in range(N):
        z=[a+b for a,b in zip(C[j],z,strict=True)]
        y=N-1-j
        w=20*(y+36)
        cost=1 if w<=26248 else max(1,(V*2**28/price[(w-26249)//2])**2)
        rows.append([ceil(Q*cost)*sum(z[max(1,W-g):]) for g in range(B)])
    return sum(rows[::-1],[])
def verify(x,doc):
    rings=doc['rings'];residues=doc['residues'];n=doc['transform']
    assert len(rings)==110 and n==2**18 and n>=2*doc['B']*N
    M=1
    for (m,a,ia,d),values in zip(rings,residues,strict=True):
        assert 2**60<=m<2**61 and m&1 and gcd(m,M)==1
        assert pow(a,n//2,m)==m-1 and a*ia%m==1 and n*d%m==1
        assert [v%m for v in x]==values
        M*=m
    assert doc['modulus']==M//m and gcd(mod,M)==1
    assert all(0<=v<=b and 2*b<doc['modulus'] for v,b in zip(x,doc['thresholds']['bounds'],strict=True))
def test(idx):
    doc=load(f'helmcert_rational_{idx}')
    for p,h in doc['deps'].items():archived(p,h)
    assert doc['column_sha256']==digest(E)
    d,w,t=doc['gates']
    assert (d,w,t)==[(235,34,178000),(165,29,191900),(90,28,212900),(45,28,235400)][idx]
    r=1421//d
    B=(1421+r+w-1)//w+r+1
    W=t//(200*w)+1
    assert B==doc['B'] and W==doc['W']
    C=cpoly(d,B,w)
    assert doc['C_sha256']==digest(sum(C,[]))
    Z=makeZ(C,W)
    assert doc['Zq_sha256']==digest(Z)
    U0=max(sum(p[j]*p[j]*sum(v) for j,v in enumerate(C)) for p in P)
    A=max(abs(a) for v in T for a in v)
    D=max(abs(a) for v in E for a in v)
    out=[(9*A)**2*37*U0**37,(9*D)**2*36*U0**36]
    out.append(out[-1]*max(Z))
    assert out==doc['thresholds']['bounds']
    verify(doc['raw'],doc)
    L=B*N
    def column(a,b):
        return nmod_poly([u*v*w%mod for u,v,row in zip(P[a],P[b],C,strict=True) for w in row],mod)
    base=[column(a,0) for a in range(9)]
    H=base[0]
    H34=H.pow_trunc(34,L);H35=H.pow_trunc(35,L)
    x,y,z=0,0,0
    idI=[(j,j*B+g) for j in range(N) for g in range(W,B)]
    idK=[(u//B,u,k%mod) for u,k in enumerate(Z) if k]
    for a in range(9):
        for b in range(a+1):
            P1=column(a,b).mul_low(H,L)
            P2=base[a].mul_low(base[b],L)
            g36=(P1+35*P2).mul_low(H34,L)
            g37=(P1+36*P2).mul_low(H35,L)
            m=1 if a==b else 2
            wt=[m*k*l%mod for k,l in zip(T[a],T[b],strict=True)]
            we=[m*k*l%mod for k,l in zip(E[a],E[b],strict=True)]
            x+=sum(wt[j]*int(g37[p]) for j,p in idI)
            y+=sum(we[j]*int(g36[p]) for j,p in idI)
            z+=sum(we[j]*int(g36[p])*k for j,p,k in idK)
    residue=[x%mod,y%mod,z%mod]
    assert [v%mod for v in doc['raw']]==residue
    den=[2**84*(2**164)**37,5000*(36*2**192)**2*(2**164)**36]
    den.append(5000*Q**2*den[1])
    values=[Fraction(v*g,q) for v,g,q in zip(doc['raw'],[1,36,36],den,strict=True)]
    values[2]*=1+Fraction(1,10**18)
    err=Fraction(1422**2*4*37*10**14*(10**18+1)*book['den_upper'],5000**2*2**212*10**12)
    assert err==Fraction(doc['K_additive_error'])
    values[2]+=err
    assert [ceil(v*10**12) for v in values]==doc['original_1e12']
    assert [ceil(v*10**24) for v in values]==doc['rounded_1e24']
    result=dict(description=__doc__,script=sha(Path(__file__).resolve()),index=idx,
                source=sha(path/f'target168_helmcert_rational_{idx}.json'),
                extra_modulus=mod,fresh_residues=residue,ceil_1e24=doc['rounded_1e24'])
    dst=new_copy(path/f'target168_helmcert_ntt_check_{idx}.json')
    dst.write_text(json.dumps(result,indent=1)+'\n',encoding='utf8',newline='\n')
    print(round(time.monotonic()-elapsed,3),idx,residue,sha(dst),flush=True)
if __name__=='__main__':
    for i in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(4)):test(i)

