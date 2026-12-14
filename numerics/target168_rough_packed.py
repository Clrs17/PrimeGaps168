"""Exact single-coefficient receipts for the denominator, the numerator,
and all 45 lower gates of the one fixed trial. See target168_rough_packed.md.
All integer and rational arithmetic. No imported ball enclosures are used.
"""
import json, sys
from math import factorial, floor, ceil
from fractions import Fraction as Q
from pathlib import Path
from flint import fmpz
import target168_rough_integer as common
from target168_rough_integer import N,L,B,C,R,Z,pack,unpack,load,say,out,sha

h=Q(1,5000)
S=1458*h
centers=(Q(3,400),Q(1,160),Q(1,192))
transition=(7,5,4)
loglo=Q(263905732961,10**11)

def exp_range(x):
    assert abs(x)<=1
    k=18
    P=sum((x**i)/factorial(i) for i in range(k))
    radius=Q(k+1,k*factorial(k))
    return P-radius,P+radius
def tiny_values():
    assert exp_range(loglo/4)[1]**4 < 14
    upper=ceil(exp_range(Q(252,320))[1]**32)
    cases=[]
    for b,m in zip(centers,transition):
        d=14*h/b
        lo,hi=exp_range(-d)
        F=10**13
        r=floor(lo*F)
        assert r>0 and hi*F < r+1
        a=Q(r,F); u=Q(r+1,F)
        assert a**m>Q(1,14)>u**(m+1)
        def step(j):
            if j<m:
                return (u**j-a**(j+1))/d
            if j==m:
                return (u**j-Q(1,14))/d+(j+1-loglo/d)/14
            return Q(1,14)
        charges=[ceil((step(j)+Q(1,500))*B) for j in range(m+2)]
        assert all(0<v<=B for v in charges)
        cases.append(dict(b=str(b),m=m,d=str(d),r=r,U=charges))
    return upper,cases

def contract(P,Qtab,U,f,k,price=False):
    n=N
    assert len(f)==n and k in (36,37)
    assert max(abs(x) for x in f)<=2**319
    assert max(abs(v) for row in Qtab for v in row)<=2**214
    assert max(abs(v) for row in P for v in row)<=2**41 and max(U)<=B
    # All intermediate bounds through the exact coefficient n-1 only.
    high=8192
    low=1280 if price else 576
    capP=2**190
    capQ=2**751 if price else 2**98
    inner=L*L*n*n*k*capQ*(capP**2)
    assert inner<1<<(low-1)
    assert n*inner*(n*capP)**(k-2)<1<<(high-1)
    mask=(fmpz(1)<<(low*n))-1
    def xy(p,t):
        return [x*y*z for x,y,z in zip(P[p],P[t],U,strict=True)]
    H=[pack(xy(0,t),low) for t in range(L)]
    A=0
    for a in range(L):
        for b in range(a+1):
            u=pack(xy(a,b),low)
            q=pack([w*x*y for w,x,y in zip(f,Qtab[a],Qtab[b],strict=True)][::-1],low)
            A=(A+(1+(a!=b))*(((u*H[0]+(k-1)*H[a]*H[b])&mask)*q))&mask
    c=unpack(A,low)
    assert max(abs(x) for x in c)<=inner
    d=pack(c,high)
    y=pack(xy(0,0),high)
    mask=(fmpz(1)<<(high*n))-1
    P2=(y*y)&mask
    P32=P2
    for _ in range(4):
        P32=(P32*P32)&mask
    v=(P32*P2)&mask
    if k==37:
        v=(v*y)&mask
    return unpack((v*d)&mask,high)[n-1]

def run():
    assert __debug__
    w=load("witness_2")
    d=load("integer")
    for path,digest in d["sources"].items():
        assert sha(out/path if path.endswith(".json") else out.parent/path)==digest
    P=w["p0"][0]
    T=[list(row) for row in zip(*w["theta"],strict=True)]
    U=load("mass")["U"]
    D0=contract(P,T,U,[1]*N,37)
    assert D0==d["D0"]
    say("D",D0==d["D0"])
    rates,avg=common.prices(w)
    E=common.erase(P,T,U)
    assert common.digest(E)==d["E"] and common.digest(avg)==d["row"]
    A0=contract(P,E,U,avg,36,True)
    assert A0==d["N0"]
    say("N",A0==d["N0"])
    high,cases=tiny_values()
    denom=C*C*R**37
    assert denom==d["D1"]
    vals=[]
    for case in cases:
        row=case["U"]
        word=row+[row[-1]]*(N-len(row))
        t=contract(P,T,word,[1]*N,37)
        assert 0<t
        vals.append(t)
        case["raw"]=t
        case["upper"]=ceil(t*S*high*500*10**24/denom)
        say("gate",case["b"],case["r"],case["upper"])
    total=ceil((vals[0]+vals[1]+43*vals[2])*S*high*500*10**24/denom)
    say("all lower gates",total,"e-24")
    assert total <= 15667425*10**6
    receipt=dict(scope=__doc__,D0_is_equal=D0==d["D0"],N0_is_equal=A0==d["N0"],
                 denom=denom,exp_hi=high,cases=cases,upper_e24=total,
                 dependencies={p.name:sha(p) for p in [Path(__file__),
                    out/"target168_rough_integer.json"]})
    dest=out/"target168_rough_packed.json"
    if "--write" in sys.argv:dest.write_bytes((json.dumps(receipt,indent=1)+"\n").encode())
    assert json.loads(dest.read_bytes())==receipt
    say("verified",sha(dest))

if __name__=="__main__":run()
