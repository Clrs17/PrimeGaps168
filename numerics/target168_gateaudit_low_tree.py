"""Integer replay of real low_8 simplex-and-midpoint prices.
All three splitting trees are independent of k. The 10^12 inflation
is applied separately to each positive vertex denominator inverse.
This script is a diagnostic and a source of integer certificates.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from pathlib import Path
from hashlib import sha256
import json

from target168_rough_low import DATA, T

ROOT = Path(__file__).resolve().parent
DEPTH, SCALE = 8, 10**12
OUT = ROOT / "results/target168_gateaudit_low_tree.json"


def parent(row, kind):
    _, a, _, c, b = row
    delta = 5*a - 2*T
    if kind == 0:
        def u(i):
            t = [a + (2*delta if i==j else 0) - (delta if i!=3 else 0)
                 for j in range(3)]
            return tuple(t+[2*T-sum(t)]), 10*c + (3*b if i == 3 else -2*b)
        return tuple(map(u,range(4))), 2*T,1000
    def v(i):
        t = (3*a+delta,)+(3*a-delta,)*4 if i==0 and kind==2 else tuple(
            3*a-(3*delta if j==i else 0) for j in range(5))
        return t, c-240
    return tuple(map(v,range(5))), 6*T,10


def children(points,i,j):
    x,y = points[i],points[j]
    midpoint = tuple(u+v for u,v in zip(x[0],y[0])),x[1]+y[1]
    double = tuple((tuple(2*z for z in pt),2*a) for pt,a in points)
    return tuple(double[:l]+(midpoint,)+double[l+1:] for l in (i,j))


def moment(pts,d,scale):
    def price(z):
        assert min(z)>0 and sum(z)==d
        B = 26*d
        r = B - sum(max(B - 125*u,0) for u in z)
        assert B <= 2*r
        den = prod(z) * (B*B+249*r*r)
        num = 250 * d**len(z) * B*B
        w = scale*num//den + 1
        assert (w-1)*den <= scale*num < w*den
        return w
    W = [price(z) for z,_ in pts]
    A = [x for _,x in pts]
    H = sum(A)
    return ((H*H+sum(x*x for x in A))*sum(W) +
            2*H*sum(x*w for x,w in zip(A,W)) +
            2*sum(x*x*w for x,w in zip(A,W)))


def replay(row,kind,scale):
    points,d,h = parent(row,kind)
    n=len(points)
    tree=[]
    def go(pts,depth):
        if depth==DEPTH:return moment(pts,d*2**DEPTH,scale)
        i,j = max(combinations(range(n),2),key=lambda pair:sum(
            (x-y)**2 for x,y in zip(pts[pair[0]][0],pts[pair[1]][0])))
        tree.append(i*n+j)
        return sum(go(c,depth+1) for c in children(pts,i,j))
    P = go(points,0)
    D = 2**DEPTH*(h*2**DEPTH)**2*scale*n*(n+1)*(n+2)
    assert len(tree)==2**DEPTH-1
    return tree,(P,D)


def ceil(f):
    return -(-f.numerator//f.denominator)


def verify(scale=SCALE):
    src=ROOT/"results/target168_rough_low_8.json"
    rows=json.loads(src.read_bytes())["rows"]
    out,trees=[],{}
    for i,(row,budget) in enumerate(zip(DATA,rows),1):
        delta=Q(5*row[1]-2*T,T)
        table=[]
        for j in range(3):
            tree,pair=replay(row,j,scale)
            assert tree==trees.setdefault(j,tree)
            table.append(pair)
        A,B,C=(Q(p,d) for p,d in table)
        four=delta**3*A/72
        five=(delta/2)**4*(B+Q(5,3)*C)/2880
        assert budget["T"]==row[0]
        c4,c5=ceil(10**12*four),ceil(10**12*five)
        assert c4<=budget["four_upper_1e12"] and c5<=budget["five_upper_1e12"]
        out.append(dict(k=i,T=row[0],upper=table,items_1e12=[c4,c5],
                        margin=[str(Q(c4,10**12)-four),str(Q(c5,10**12)-five)]))
    assert len(out)==len(DATA)==len(rows)==5
    return dict(scale=scale,depth=DEPTH,rows=out,trees=trees,
                sha256_low8=sha256(src.read_bytes()).hexdigest())


if __name__=="__main__":
    verified=verify()
    OUT.write_text(json.dumps(verified,indent=1)+"\n",encoding="utf8")
    for row in verified["rows"]:
        print(row["k"],row["items_1e12"],[float(Q(f)) for f in row["margin"]])
