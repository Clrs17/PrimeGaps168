"""Exact chambers for the upper cuts of target168_rough_flag.
Use the 16 inherited leaves of target168_wide_classes, not a new LP or heuristic
coverage. Internal vertices are reduced integer barycentric numerators."""
from pathlib import Path
from fractions import Fraction as Q
from math import gcd,prod,factorial
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json,sys
from target168_wide_classes import data,check
ROOT=Path(__file__).resolve().parent
U=10**6
def bits(n):
    while n:
        v=n&-n
        yield v.bit_length()-1
        n^=v
def norm(x):
    d=gcd(*x)
    return tuple(t//d for t in x)
def simplex(k,lam):
    v=[]
    for i in range(k):
       x=norm((lam*(k-i),)*i+(U-lam*i,)*(k-i))
       v.append((x,((1<<k)-1)^(1<<i)))
    return v
def faces(masks):
    res={}
    for i,m in enumerate(masks):
        for j in bits(m):res[j]=res.get(j,0)|(1<<i)
    return res
def split(v,bitsel,a,both=True):
    if not v:return [],[]
    h=[a*sum(x)-U*sum(x[j] for j in bits(bitsel)) for x,m in v]
    if min(h)>=0:return v,[]
    if max(h)<=0:return [],v
    ft=faces(m for x,m in v)
    nextbit=1<<(max(ft)+1)
    lower=[];upper=[]
    for i,(x,m) in enumerate(v):
        if not h[i]:
           lower.append((x,m|nextbit)); upper.append((x,m|nextbit))
        elif h[i]>0:lower.append((x,m))
        else:upper.append((x,m))
    for i,(x,m) in enumerate(v):
        if h[i]<=0:continue
        for j,(y,n) in enumerate(v):
            if h[j]>=0:continue
            mask=m&n
            if mask.bit_count()<len(x)-2:continue
            line=(1<<len(v))-1
            for l in bits(mask):line&=ft[l]
            if line.bit_count()!=2:continue
            w=norm(tuple(h[i]*b-h[j]*a for a,b in zip(x,y)))
            lower.append((w,mask|nextbit));upper.append((w,mask|nextbit))
    return lower,upper
def trians(v,k):
    ft=sorted(set(faces(m for x,m in v).values()))
    @lru_cache(None)
    def step(F,r):
        if F.bit_count()==r:return [tuple(bits(F))]
        faces1={m&F for m in ft if m&F!=F and (m&F).bit_count()>=r-1}
        fs=[m for m in faces1 if not any(m!=b and (m&b)==m for b in faces1)]
        i=max(bits(F),key=lambda j:sum(1 for m in fs if (m>>j)&1))
        return [(i,)+tail for g in sorted(fs) if not (g>>i)&1 for tail in step(g,r-1)]
    for ids in step((1<<len(v))-1,k):
        yield tuple(v[i][0] for i in ids)
def determinant(A):
    M=[list(r) for r in A]
    k=len(M);d=1
    for i in range(k-1):
       j=next(q for q in range(i,k) if M[q][i])
       M[i],M[j]=M[j],M[i]
       for s in range(i+1,k):
          for u in range(i+1,k):
             M[s][u]=(M[s][u]*M[i][i]-M[s][i]*M[i][u])//d
       d=M[i][i]
    return abs(M[-1][-1])
def volume(simplex):
    return Q(determinant(simplex),prod(map(sum,simplex))*factorial(len(simplex)-1))
@lru_cache(None)
def leaves(k):
    full,down,_=data(k)
    def replay(node,small,chosen):
        assert not small&{full^i for i in small}
        x=list(map(Q,node['w']))
        assert check(k,chosen,x,{int(i):Q(v) for i,v in node['u'].items()},Q(node['y']))
        if x[-1]>=Q(9,20):return []
        if len(small)==1<<(k-1):
           assert all(a in small or full^a in small for a in range(full+1))
           maximal=[s for s in small if all(q==s or s not in down[q] for q in small)]
           return [(x[-1],sorted(small),maximal)]
        z=node['branch']
        assert z not in small and full^z not in small
        assert len(node['next'])==2
        return sum((replay(ch,small|down[r],chosen+[r]) for ch,r in zip(node['next'],(z,z^full))),[])
    tree=json.loads((ROOT/'results'/'target168_wide_classes.json').read_bytes())[str(k)]
    return replay(tree,down[1<<(k-1)],[1<<(k-1)])
def ranks(v,labels,k):
    def go(poly,j,count):
        if not poly:return
        if j==len(labels):
            yield poly,tuple(count)
            return
        for i in range(k):
            if not poly:return
            lower,higher=split(poly,1<<i,labels[j])
            if higher:yield from go(higher,j+1,count+[i])
            poly=lower
        if poly:yield from go(poly,j+1,count+[k])
    yield from go(v,0,[])
def chambers(k,a,labels):
    assert a<450000 and k>=3 and k<=9
    lam=U-2*a
    if k*lam>=U:return
    for index,(amin,small,maximal) in enumerate(leaves(k)):
        if amin>=Q(a,U):continue
        poly=simplex(k,lam)
        for s in maximal:
            poly,_=split(poly,s,a)
            if not poly:break
        if poly:
            for t,c in ranks(poly,labels,k):
                yield index,small,c,t
def sample(k,a,labels):
    stats=Counter()
    for j,sm,c,poly in chambers(k,a,labels):
        stats['poly']+=1;stats['v']+=len(poly)
        for t in trians(poly,k):
            stats['n']+=1
            stats['vol']+=float(volume(t))
    print(a,k,stats,flush=True)
if __name__=='__main__':
 for a in [420450,424480,428660,432580,436620,440620,444600,448580]:
    for k in range(3,min(10,1+U//(U-2*a))):
        sample(k,a,[208000, U-a-365000, U-2*a+120000] if a<435000 else [208000,U-a-375000])
