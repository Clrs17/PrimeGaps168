"""Outward dyadic cells of the actual Dickman mass at cap 749.5*h.
See target168_rough_mass.md. No empirical floating point comparisons.
"""
from fractions import Fraction as F
from pathlib import Path
from math import ceil, factorial
import json, hashlib, sys

here = Path(__file__).resolve().parent
target = here/'results/target168_rough_mass.json'
N, B, CAP = 40, 2**108, F(1499, 2)
def primitive(j):
    if j <= CAP:
        return F(j), F(j)
    x = (j-CAP)/(j+CAP)
    assert 0 < x < F(1,3)
    L = 2*sum(x**(2*k+1)/(2*k+1) for k in range(N))
    rem = 2*x**(2*N+1)/(1-x*x)
    return 2*j-CAP-j*(L+rem), 2*j-CAP-j*L

def integer_primitive(j):
    # Common positive denominator. A second implementation for ease of
    # translating the evaluation to natural arithmetic in the kernel.
    if j <= 749:
        return (j, j, 1)
    p, q, f = 2*j-1499, 2*j+1499, factorial(2*N)
    t = q*q-p*p
    v = q**(2*N-1)
    d = 2*f*v*t
    a = sum((f//k)*p**k*q**(2*N-1-k) for k in range(1,2*N,2))
    hi = (4*j-1499)*f*v*t - 4*j*a*t
    lo = hi - 4*j*p**(2*N+1)*f
    return (lo,hi,d)

def main():
    assert __debug__
    w = [primitive(j) for j in range(1423)]
    t = [integer_primitive(j) for j in range(1423)]
    assert all((F(l,d),F(u,d)) == p for p,(l,u,d) in zip(w,t))
    assert max(h-l for l,h in w) < F(1, B)
    U = []
    for j in range(1422):
        lower,upper = w[j+1][0]-w[j][1],w[j+1][1]-w[j][0]
        v = min(B,ceil(B*upper))
        a,_,b = t[j]
        _,c,d = t[j+1]
        assert v == min(B, ((c*b-a*d)*B+b*d-1)//(b*d))
        assert max(F(1,4),F(v-4,B)) <= lower <= upper <= F(v,B) <= 1
        if j <= 748: assert v == B and lower == upper == 1
        U.append(v)
    assert all(x>=y for x,y in zip(U,U[1:]))
    js = dict(cap='1499/10000',step='1/5000',J=1421,terms=N,denominator=B,
              delta='1/2^106',U=U)
    if '--write' in sys.argv:
        target.write_bytes((json.dumps(js,separators=(',',':'))+'\n').encode())
    assert js == json.loads(target.read_bytes())
    print('U',len(U),U[748],U[749],U[-1],hashlib.sha256(target.read_bytes()).hexdigest())
if __name__ == '__main__':main()
