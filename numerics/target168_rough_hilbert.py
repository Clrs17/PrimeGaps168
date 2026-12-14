"""Floating trial only. Rough events on original 37-site cross term.
See target168_rough_hilbert.md. No positivity or analytic claim from these grids.
"""
import os
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name]='1'
from math import factorial,prod,ceil
from collections import Counter
import itertools as it
import json,sys,time
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix,diags
from scipy.sparse.linalg import lsmr
start=time.time()
def show(*v): print('%.2f'%(time.time()-start),*v,flush=True)
def rough(n,r,k,mx): # nondecreasing exponents, sum n; no subset in K+1..N-K-1
    mid=((1<<(n-mx))-1)^((1<<(mx+1))-1)
    def rec(u,h,j,ms,ps):
        if j==1:
            if h>=u and not (1<<h)&mid:yield ps+(h,)
            return
        for i in range(u,min(mx,h//j)+1):
            d=ms<<i
            if not d&mid:yield from rec(i,h-i,j-1,ms|d,ps+(i,))
    yield from rec(r,n,k,1,())
def allsums(x):
    u=[0]
    for v in x:u+=[t+v for t in u]
    return u
def key(x,m):return tuple(t for j,t in enumerate(x) if m>>j&1)
def alt(s,A):return sum((-1)**((b^s).bit_count()) for b in A if b&s==s)
def partition(u,lim,ss,start):
    x=u&-u
    a=u^x
    while a:
        t=u^a
        if ss[t]<=lim and ss[a]<=2*lim:
            y=a&-a
            z=a^y
            while z:
                v=a^z
                if ss[v]<=lim and ss[z]<=lim and min(ss[t],ss[v],ss[z])<=start:
                    yield tuple(sorted((ss[t],ss[v],ss[z])))
                z=(z-1)&(a^y)
        a=(a-1)&(u^x)

def entry(x,K,U,B,terms):
    ss=allsums(x);full=len(ss)-1
    small=[i for i,s in enumerate(ss) if s<=K]
    assert 2*len(small)==len(ss)
    if x[-1]>K: # a large prime, small sets form a power set
        return {('t',*x[:-1]):1},ss,1
    y=Counter()
    for b in small:
        ab=alt(b,small)
        if ab:y[('t',*key(x,b))]+=ab
    if 'u' in terms:
        for b in small[1:]:
            c=full^b
            # May set aside any subproduct with size strictly below 1-a-I
            # provided the rest of the specified primes has size < a.
            if ss[c]>K+B:continue
            if any(0<ss[d]<=B and d&c==d and ss[c^d]<=K for d in small[1:]):
                y[('u',*key(x,c))]+=1
    if 'r' in terms:
        for t in partition(full,K,ss,U):
            y[('r',*t)]+=1
    if 'p' in terms:
        for b in small[1:]:
            if b.bit_count()>1 and 'd' not in terms:continue
            if ss[b]>U:continue
            for t in partition(full^b,K-ss[b],ss,U):
                y[('p',*key(x,b),*t)]+=1
    return y,ss,0
def profile(ss,ors):
    s=np.asarray(ss)
    a=s<max(ors)
    idx=np.flatnonzero(a)
    return np.minimum(np.array(ors)[None,:]-s[a,None],1e9).clip(0).T@np.array([(-1)**(int(i).bit_count()) for i in idx])/ors
def build(N,a,cut,zeta,terms,outer):
    K=int(a*N-1e-9);R=ceil((1-2*a)*N+1.e-10);U=int(cut*N);B=int(zeta*N)
    show('cells',N,K,R,U,B,'effective',[(i+.5)/N for i in (K,R-1,U,B)],'basis',terms)
    cols={('t',):0}
    j=[];v=[];ip=[0];allx=[];p=[];dens=[];array=[]
    for k in range(2,N//R+1):
        for x in rough(N,R,k,K):
            y,ss,lg=entry(x,K,U,B,terms)
            allx.append(x)
            dens.append(N/prod(x)/prod(factorial(i) for i in Counter(x).values()))
            p.append(k*2+lg)
            for key1,t in y.items():
                if t:
                    j.append(cols.setdefault(key1,len(cols)));v.append(t)
            ip.append(len(j))
            array.append(profile(ss,np.array(outer)*N))
        show('k',k,'size',len(dens),len(cols),len(j))
    mat=csr_matrix((np.asarray(v,float),j,ip),shape=(len(dens),len(cols)))
    return dict(x=allx,cols=cols,dens=np.array(dens),p=np.array(p),array=np.array(array),mat=mat)
def solve(data,s,idx,gm,la,lim=400,rtol=1.e-11):
    a=data['array'][:,idx]
    cc=(1-gm)/s+gm/la
    den=(1-gm)*a*a+gm
    vec=data['dens']/den
    M=diags(np.sqrt(vec))@data['mat']
    norm=np.sqrt(M.power(2).sum(axis=0).A1[1:])
    A=M[:,1:]@diags(1/np.maximum(norm,1.e-12))
    b=-M[:,0].toarray().ravel()
    sol=lsmr(A,b,atol=rtol,btol=rtol,maxiter=lim)
    w=np.r_[1.,sol[0]/norm]
    cost=vec*(data['mat']@w)**2
    q=np.bincount(data['p'],weights=cost)
    R=sum(q)
    rate=R/(1+R)*cc
    show('gm',gm,'nit',sol[2],'R %.8f'%R,'b %.8f'%(s*rate),'beta %.8f'%(.22459*rate),'cost by k/L',q[4:].round(5))
    return dict(s=s,gamma=gm,nit=sol[2],b=s*rate,beta=.22459*rate,R=R,byclass=q.tolist()),w
def main():
    N=int(sys.argv[1]);a,u,I=map(float,sys.argv[2:5]);terms=sys.argv[5]
    outer=list(map(float,sys.argv[6:])) or [.2857,.3144]
    la=1-2*a;cut=la+u;zeta=1-a-I-.00001
    g=build(N,a,cut,zeta,terms,outer)
    show('mass',np.bincount(g['p'],weights=g['dens'])[4:],'col sizes',Counter((t[0],len(t)) for t in g['cols']))
    data=[];weight=None;best=1.e10
    for i,s in enumerate(outer):
        for gm in [.002,.015,.035,.08,.16,.3]:
            line,W=solve(g,s,i,gm,la)
            data.append(line)
            if line['b']<best:
                best=line['b'];weight=W
    result=Path(__file__).with_name('results')/('target168_rough_hilbert_'+str(N)+'_'+str(round(a*1.e6))+'_'+terms+'.json')
    show('best',best,result)
    result.write_text(json.dumps(dict(status='DIAGNOSTIC_DISCRETE_NONCERTIFIED',grid=N,a=a,u=u,I=I,terms=terms,rows=data,wt={' '.join(map(str,k)):weight[j] for k,j in g['cols'].items()}),separators=(',',':'))+'\n')
if __name__=='__main__':main()
