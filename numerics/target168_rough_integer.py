"""Exact integer recovery of D and 40-subcell N. See target168_rough_integer.md.
This computation is independent of the real-ball evaluation and the four gate rows.
"""
import hashlib, json, sys, time
from pathlib import Path
from math import factorial
from fractions import Fraction
from flint import fmpz, fmpz_poly

here = Path(__file__).resolve().parent
out = here / 'results'
N, L = 1422, 9
B, C, R, Z = 2**108, 2**42, 2**192, 2**96
assert R == B*C*C
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(s):
    return json.loads((out / ('target168_rough_'+s+'.json')).read_bytes())
def digest(arr):
    return hashlib.sha256(json.dumps(arr,separators=(',',':')).encode()).hexdigest()
start = time.monotonic()
def say(*a):
    print(round(time.monotonic()-start,2), *a, flush=True)
def pack(seq,bits):
    # Signed digits. Subtract the zero word before taking the least residue.
    lim = 1 << (bits-1)
    assert bits%8 == 0 and len(seq)==N and all(-lim <= i < lim for i in seq)
    hp = int.from_bytes(lim.to_bytes(bits//8,'little')*N,'little')
    y = int.from_bytes(b''.join((x+lim).to_bytes(bits//8,'little') for x in seq),'little')
    return fmpz((y-hp) % (1<<(bits*N)))
def unpack(z,bits):
    step = bits//8
    lim = 1 << (bits-1)
    hp = int.from_bytes(lim.to_bytes(step,'little')*N,'little')
    b = ((int(z)+hp) % (1<<(bits*N))).to_bytes(step*N,'little')
    return [int.from_bytes(b[i:i+step],'little')-lim for i in range(0,len(b),step)]
def prices(w):
    T,a,v=w['T'],w['b'],w['price']
    assert len(T)==18 and len(a)==19 and T[0]==524960 and T[-1]==537000
    assert sorted(T)==T and sorted(a)==a and a[0]==0
    assert len(v)==1446 and v[-1]>0 and sorted(v,reverse=True)==v
    assert (w['X'],w['step'],w['op'],w['gamma'])==(262480,20,2**28,4000)
    den=10**8*2**28
    def selected(j):
        if j>26248:
            return -((996000*89000+4000*208000)*2**28*Z)//(208000*89000*v[(j-26249)//2])
        s=den
        for k,t in enumerate(T):
            i=(t-10*j-262480)//20
            assert i>=0
            if i<len(v):s+=(a[k+1]-a[k])*v[i]
        return den*Z//s
    rates=[selected(j) for j in range(29141)]
    assert all(-2**31*Z<=x<=Z for x in rates)
    assert all(y<=x for x,y in zip(rates,rates[1:]))
    # Weight of each pair 2i+1,2i+2 from base-2^192 digits.
    assert 40**36<R
    poly=sum(R**i for i in range(1,41))**36
    digits=poly.to_bytes(24*1441,'little')
    c=[int.from_bytes(digits[i:i+24],'little') for i in range(0,len(digits),24)]
    b=[c[i]+c[i+1] for i in range(1,1441,2)]
    assert b==load('dice')['counts'] and sum(b)==40**36
    mass=[sum(v*rates[20*y+i+1] for i,v in enumerate(b)) for y in range(N)]
    return rates,mass

def erase(P,T,U):
    # Reversed polynomial product, with an independent direct fmpz_poly check.
    bits=256
    assert N*(36+L)*B*2**(41+49) < 1<<(bits-1)
    mask=(fmpz(1)<<(bits*N))-1
    weighted=[[u*x for u,x in zip(U,Pl)] for Pl in P]
    p=[pack(a,bits) for a in weighted]
    t=[pack(b[::-1],bits) for b in T]
    corr=sum(a*b for a,b in zip(p,t))
    E=[unpack((36*p[0]*tl+(corr if l==0 else 0))&mask,bits)[::-1] for l,tl in enumerate(t)]
    check=sum(fmpz_poly(a)*fmpz_poly(b[::-1]) for a,b in zip(weighted,T))
    for l in range(L):
        h=36*fmpz_poly(weighted[0])*fmpz_poly(T[l][::-1])
        if l==0:h+=check
        assert E[l]==[int(h[N-1-y]) for y in range(N)]
    return E
def gram(P,T,U,E,mass,verify=True):
    bits=7680
    assert 37*(N*B*2**82)**37 < 1<<(bits-1)
    mask=(fmpz(1)<<(bits*N))-1
    def rows(a,b):
        return [x*y*z for x,y,z in zip(a,b,U)]
    def mul(a,b):
        return (a*b)&mask
    def make_power(a,n):
        if n==1:return a
        b=make_power(a,n//2)
        z=mul(b,b)
        return mul(z,a) if n%2 else z
    col=[pack(rows(p,P[0]),bits) for p in P]
    base=col[0]
    powers=[make_power(base,34)]
    powers.append(mul(powers[0],base))
    def check_power(a,n):
        if n==1:return a
        b=check_power(a,n//2)
        z=(b*b).truncate(N)
        return (z*a).truncate(N) if n%2 else z
    cc=[fmpz_poly(rows(p,P[0])) for p in P]
    xp=[check_power(cc[0],34)]
    xp.append((xp[0]*cc[0]).truncate(N))
    totals=[[0]*N for _ in range(2)]
    for a in range(L):
        for b in range(a+1):
            coeff=rows(P[a],P[b])
            first=mul(pack(coeff,bits),base)
            second=mul(col[a],col[b])
            for i,(k,Q) in enumerate(((36,E),(37,T))):
                terms=mul((first+(k-1)*second)&mask,powers[i])
                gs=unpack(terms,bits)
                if verify:
                    q=((fmpz_poly(coeff)*cc[0]+(k-1)*cc[a]*cc[b]).truncate(N)*xp[i]).truncate(N)
                    assert all(int(q[y])==g for y,g in enumerate(gs))
                for y,v in enumerate(gs):
                    totals[i][y]+=(1 if a==b else 2)*v*Q[a][y]*Q[b][y]
        say('paired slot',a)
    assert all(min(row)>=0 for row in totals)
    return sum(totals[1]),sum(w*v for w,v in zip(mass,totals[0])),[digest(r) for r in totals]
def run():
    assert __debug__
    w=load('witness_2')
    assert sha(out/'target168_rough_witness_2.json')=='238994f35bae9c1eafb4a3d1ec041b7515af8ead32f2bc5c60ec559a17cdeb87'
    assert sha(out/'target168_rough_mass.json')=='5d4782c8ec56c0ca325aea18b78d0d05200c529bfcca182e32b2f38ad9c1e8d1'
    assert len(w['p0'])==1 and w['J']==N-1 and w['m']==20 and w['scale']==C
    P=w['p0'][0]; T=[list(row) for row in zip(*w['theta'],strict=True)]
    U=load('mass')['U']
    assert len(U)==N and min(U)>=B//4 and max(U)<=B
    assert len(P)==len(T)==L and all(len(row)==N for row in P+T)
    assert max(abs(i) for a in P for i in a) < 2**41
    assert max(abs(i) for a in T for i in a) < 2**49
    rates,mass=prices(w)
    say('price')
    E=erase(P,T,U)
    say('exact erasure')
    D0,N0,H=gram(P,T,U,E,mass)
    D1=C*C*R**37
    N1=5000*36*R**38*Z*40**36
    D=Fraction(D0,D1)
    Nraw=Fraction(N0,N1)
    tarD=Fraction(1000000000042,10**12)
    tarN=Fraction(1001043559689,10**12)
    delta=Fraction(1,2**106)
    err=2**31*152*delta*N*37*tarD/5000
    assert D<=tarD and Nraw-err>=tarN
    def lo(v):return int(v*10**30)
    say('D upper',lo(D)+1,'N lower',lo(Nraw-err),'err upper',lo(err)+1)
    data=dict(scope=__doc__,D0=D0,D1=D1,N0=N0,N1=N1,
        bits=7680,scale=10**30,Dupper=lo(D)+1,Nlower=lo(Nraw-err),errUpper=lo(err)+1,
        price=digest(rates),row=digest(mass),E=digest(E),squares36_37=H,
        sources={p.name:sha(p) for p in [Path(__file__)]+[
            out/('target168_rough_'+s+'.json') for s in ('witness_2','dice','mass')]})
    dest=out/'target168_rough_integer.json'
    if '--write' in sys.argv:
        dest.write_bytes((json.dumps(data,indent=1)+'\n').encode())
    assert json.loads(dest.read_bytes())==data
    say('verified',sha(dest))
if __name__=='__main__':run()
