"""A full one-slot 37-axis erasure and overlap calculation for joint_design §6.
Floating screen. All cells, no fragmented caps or 98-row projection, no change to frozen F3."""
import os
for key in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','NUMEXPR_NUM_THREADS'):os.environ[key]='1'
import numpy as np
from scipy.fft import rfft,irfft,next_fast_len
import scipy.linalg as la
import scipy.sparse.linalg as sla
from pathlib import Path
import json,time,sys
from threadpoolctl import threadpool_limits
out=Path(__file__).resolve().parent/'results'
temp=out.parents[1]/'numerics'/'runtime'/'target168-slot'
temp.mkdir(exist_ok=True,parents=True)
start=time.monotonic()
def log(*args): print(round(time.monotonic()-start,2),*args,flush=True)
def pool(a,b):
    # d nonincreasing as inner labels run below the frontier
    stack=[]
    for i,(u,v) in enumerate(zip(a,b)):
        stack.append((u,v,1))
        while len(stack)>1 and stack[-2][0]*stack[-1][1]>stack[-1][0]*stack[-2][1]:
            p=stack.pop();q=stack.pop()
            stack.append(tuple(x+y for x,y in zip(p,q)))
    return np.concatenate([np.full(k,min(1.,np.sqrt(v/u))) for u,v,k in stack])
def operate(A,Y):
    return np.einsum('nij,nj->ni',A,Y)
def fixed(J,S,c,L,z=0):
    h=S/(J+18.5)
    x=(np.arange(J+1)+.5)*h/.2624989
    # The common exp(t) term rescales the radial spline and can be used to improve conditioning.
    base=(.10636/(1+x/100)+.89364/(1+177.25*x))*np.exp(c*x*x-14.*x)
    if z==1: base=1/(1+119*x)*np.exp(-6*x)
    if z==2: base=(.13+.87/(1+140*x))*np.exp(c*x*x-13*x)
    base/=la.norm(base)
    a=2*x/(.040+x)-1
    pol=np.polynomial.chebyshev.chebvander(a,L-1).T
    return h,pol*base[None,:]
class Slot:
  def conv(self,p,q):
    return np.convolve(p,q)[:self.J+1]
  def gram(self,k):
    G=np.empty((self.J+1,self.R,self.R))
    for i in range(self.F):
      for j in range(i+1):
        a=self.P[i]; b=self.P[j]
        vv=a[0]*b[0]
        D=np.polynomial.polynomial.polypow(vv,k-2)[:self.J+1]
        A=self.conv(D,vv)
        left=[p*b[0] for p in a]
        right=[self.conv(D,p*a[0]) for p in b]
        for s in range(self.L):
            for t in range(self.L):
                x=i*self.L+s;y=j*self.L+t
                if x<y:continue
                G[:,x,y]=G[:,y,x]=self.conv(A,a[s]*b[t])+(k-1)*self.conv(left[s],right[t])
    return G
  def __init__(self,J,S,cs,L=10,mode=0,short=.23,relative=2e-11):
    self.J=J;self.L=L;self.F=len(cs);self.R=L*len(cs)
    self.par=dict(J=J,S=S,cs=cs,L=L,mode=mode,short=short,relative=relative)
    P=[]
    for c in cs:
        m=0 if c>=-100 else int(-100-c)
        self.h,p=fixed(J,S,max(-50,c) if not m else 4,L,m or mode)
        P.append(p)
    self.P=np.array(P)
    self.D=self.gram(37)
    self.G=self.gram(36)
    self.K=K=next_fast_len(2*J+1)
    self.RP=rfft(self.P,K,axis=2)
    self.HP=self.RP[:,0,:]
    w=np.sqrt(np.maximum(np.diagonal(self.D,axis1=1,axis2=2),1e-80))
    E=self.D/w[:,None,:]/w[:,:,None]
    eig,V=np.linalg.eigh(E)
    keep=eig>relative*eig[:,-1:]
    keep[:int(short*J)]=False
    E=np.where(keep,1./np.sqrt(np.maximum(eig,1e-10*relative)),0.)
    self.W=V*E[:,None,:]/w[:,:,None]
    self.WT=np.ascontiguousarray(self.W.transpose(0,2,1))
    self.ks=np.flatnonzero(keep)
    self.n=len(self.ks)
    self.rad=(np.arange(J+1)+18.)*self.h
    log('init',self.par,'dimension',self.n,'h',self.h,'minD',w[int(short*J):].min())
  def er(self,V,adj=False):
    V=V.reshape(self.J+1,self.F,self.L)
    h=self.J+1
    if not adj:V=V[::-1]
    v=rfft(V.transpose(1,2,0),self.K)
    z=self.HP[:,None,:]*v
    if adj:z+=self.RP*(v[:,0:1,:]/36.)
    else:z[:,0,:]+=np.sum(self.RP*v,axis=1)/36.
    u=irfft(z,self.K)[:,:,:h].transpose(2,0,1)
    return (u if adj else u[::-1]).reshape(h,self.R)
  def vec(self,x):
    Y=np.zeros((self.J+1,self.R))
    Y.ravel()[self.ks]=x
    return operate(self.W,Y)
  def image(self,x):
    Y=self.er(self.vec(x))
    return 36*self.h*np.sum(Y*operate(self.G,Y),axis=1)
  def calc(self,x,w):
    v=self.vec(x)
    M=36*self.h*w[:,None]*operate(self.G,self.er(v))
    return operate(self.WT,self.er(M,True)).ravel()[self.ks]
  def eigen(self,w,v0=None,tol=2e-8):
    A=sla.LinearOperator((self.n,)*2,matvec=lambda v:self.calc(v,w),dtype=float)
    vals,V=sla.eigsh(A,k=1,v0=v0,tol=tol,ncv=12,which='LA',maxiter=2000)
    v=V[:,0];val=vals[0]
    B=self.vec(v)
    norm=np.sum(B*(operate(self.D,B)))
    if val>3 or abs(norm-1)>3e-5:log('alert',val,norm)
    return v,val
  def cut(self,c):
    return np.clip(.5+(c-self.rad)/self.h,0.,1.)
  def trial(self,T,X,beta=.758187,evals=12,cap=24,saveas=None):
    J=self.J
    U=self.cut(X)
    V=T-X
    n=int(np.ceil(max(self.rad[-1]-V,0)/self.h))+1
    xx=np.arange(n+1)*self.h
    A=-np.diff(np.array([self.cut(X-a) for a in xx]),axis=0)
    B=np.diff(np.array([self.cut(V+a) for a in xx]),axis=0)
    D=beta/(.49999-(V+xx[1:]))
    w=U.copy()
    v=None;rows=[]
    for i in range(evals+1):
      v,val=self.eigen(w,v)
      g=self.image(v)
      low=np.maximum(A@g,1e-26);high=np.maximum(B@g,1e-26)*D
      d=np.maximum(pool(low,high),D/(D+cap))
      w=U-(d@A+((1/d-1)*D)@B)
      uncon=g@U;real=g@w
      rows.append([val,uncon,real,float(sum(g)),np.min(d),np.max(d)])
      if i in (0,1,5,evals):log('step',T,X,i,*[round(f,9) for f in rows[-1][:3]])
      if i>1 and real-rows[-2][2]<2e-8:break
    if saveas:np.savez(temp/(saveas+'.npz'),theta=self.vec(v),P=self.P,g=g,w=w,v=v,d=d)
    return dict(T=T,X=X,beta=beta,cap=cap,initial=rows[0],last=rows[-1],history=rows)
if __name__=='__main__':
  with threadpool_limits(1):
    for arg in sys.argv[1:]:
      J,S,cs,L=[(450,.2672,[4],12),(800,.2672,[4],12),
        (450,.275874,[4],12),(450,.286,[4],12),
        (750,.286,[4],12),(450,.286,[-3,5,12],7),(550,.275874,[-3,5,12],8),
        (1000,.286,[-3,5,12],8),(450,.286,[-101],12),(450,.286,[0,6,12,-101,-102],7)][int(arg)]
      A=Slot(J,S,cs,L)
      rows=[]
      for T in ([.52968] if S<.27 else [.52968,.531,.532,.533,.534,.53554]):
        rows.append(A.trial(T,.26248,saveas='trial_'+arg+'_'+str(int(T*100000))))
        (out/('target168_joint_slot_'+arg+'.json')).write_text(json.dumps(dict(scope=__doc__,par=A.par,values=rows),indent=2)+'\n')
