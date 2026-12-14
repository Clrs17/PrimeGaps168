"""Diagnostic only, simultaneous nested rough projections. See target168_rough_flag.md.
All angle trials ignore the fragmented caps, the gates, S5 auxiliary prices and support losses.
"""
from target168_joint_price import *
import target168_rough_hilbert as rh
def prices(N,s,gamma,la=.089,terms='urp'):
    # T,a,u,I for assumed available cross data. The last entries are sensitivities.
    rows=[
    (.525,.4002,.101,.3377),(.526,.40435,.107,.3415),(.527,.40835,.113,.3455),
    (.528,.41235,.119,.3495),(.529,.41638,.125,.352),
    (.52968,.41965,.129485,.365),
    (.530,.42045,.1288,.3556),(.53035,.42184,.128,.3565),
    (.5307,.42326,.127,.35774),(.531,.42448,.126,.359),
    (.5315,.42665,.125,.3606),(.532,.42866,.12395,.3624),
    (.5325,.43057,.1228,.364),(.533,.43258,.1211,.366),
    (.534,.43662,.1184,.3695),(.535,.44062,.11574,.373),
    (.536,.44460,.1130,.3768),(.537,.44858,.11020,.3800),
    (.53788,.45179,.1075,.3830),(.53865,.45482,.1054,.3860)]
    curves=[[] for _ in s]
    for i,(t,a,u,I) in enumerate(rows):
        # choose N so aN and lambda N are nearly on cell half steps
        n=min(range(N-int(.12*N),N+int(.12*N)+1),key=lambda n:((a*n)%1-.38)**2+((n*(u+1-2*a))%1-.5)**2)
        cut=1.0 if 1.5*a-.5+0.000008<=u+1.e-10 else u+1-2*a
        y=rh.build(n,a,cut,1-a-I-.00002,terms,s)
        for j,s0 in enumerate(s):
            q,_=rh.solve(y,s0,j,gamma,la,lim=240,rtol=1.e-7)
            curves[j].append([t,a,u,I,n,q['R']/(1+q['R'])])
        log('row',t,n,*[round(c[-1][-1],7) for c in curves])
    return curves
def order(a):
   return np.minimum.accumulate(np.asarray(a)[::-1])[::-1]
def update(p,q): # optimal monotonically decreasing weights minimising p*w + q/w
    z=[]
    for r,s in zip(p,q):
        z.append((r,s,1))
        while len(z)>1 and z[-2][1]*z[-1][0]<z[-2][0]*z[-1][1]:
            a=z.pop();b=z.pop()
            z.append(tuple(x+y for x,y in zip(a,b)))
    return np.concatenate([np.full(k,np.sqrt(y/x)) for x,y,k in z])

class Flag(Bound):
  def trial(self,steps,beta,C,X=.26248,evals=28,cap=150,saveas=None,skew=0,bmin=0,v0=None):
    y=self.rad
    U=self.cut(X);B=1-U
    t=np.array(steps)
    W=np.diff(np.r_[0.,order(beta)])
    assert min(W)>=-1e-10 and max(t)<=1.
    h=(y[-1]-y[0])/(len(y)-1)
    # center thresholds. y+z>T uses the first allowed z.
    lo=max(0,np.searchsorted(y,X-h))
    n=len(y)-lo
    jl=np.maximum(0.,np.minimum(n,(t[:,None]-y[None,:]-y[lo])/h+skew))
    K=np.zeros((len(y),n+1))
    l=jl.astype(int);w=jl-l
    for v,a,b in zip(W,l,w):
        K[np.arange(len(y)),a]+=v*(1-b)
        K[np.arange(len(y)),np.minimum(n,a+1)]+=v*b
    K=K[:,:-1]
    if np.isscalar(C):C=np.full(n,C)
    rw=U.copy()
    v=None if v0 is None else v0
    steps0=[]
    r=np.ones(len(y))
    for a in range(evals):
      v,val=self.eigen(rw,v)
      g=self.image(v)
      for _ in range(30):
        p=np.maximum((g*r*r*U)@K,1.e-30)
        q=np.maximum((C*B[lo:])*g[lo:],1.e-30)
        w=np.maximum(np.max(C)/cap,update(p,q))
        # cap is the maximum outer coefficient. The entire lower endpoint is constant.
        r=1./(1.+K@w)
      rw=U*r
      rw[lo:]-=B[lo:]*C/w
      real=g@rw
      row=[val,g@U,real,float(g.sum()),float(g@(U*r)),float(min(w)),float(max(w)),float(np.min(r[U>0]))]
      if a in (0,2,8,evals-1):log('new',X,a,*np.round(row,8))
      steps0.append(row)
      if a>2 and real-steps0[-2][2]<1.e-8:break
    if saveas:np.savez(temp/(saveas+'.npz'),theta=self.vec(v),P=self.P,g=g,w=rw,v=v,r=r,price=w)
    return dict(X=X,cap=cap,steps=list(steps),beta=list(beta),skew=skew,first=steps0[0],last=steps0[-1],iters=len(steps0))
def read(f):
    return json.loads((out/('target168_rough_flag_prices_'+str(f)+'.json')).read_bytes())
def run(k):
    np.random.seed(844)
    J,S,cs,L,F,R=[
      (620,.286,[0,9,-101],7,'a',0),
      (950,.286,[0,9,-101],7,'a',0),
      (850,.280,[0,9,-101],7,'a',1),
      (760,.275875,[0,9,-101],7,'a',2),
      (850,.290,[0,9,-101],7,'a',3),
      (1200,.286,[0,9,-101],7,'b',0)
    ][int(k[0])]
    if len(k)>1:F=k[1]
    obj=read(F);s=obj['s'][R];g=obj['gamma'];la=obj['la']
    data=np.array(obj['curves'][R])
    t=data[:,0];b=data[:,-1]
    B=(1-g)/s+g/la
    A=Flag(J,S,cs,L,relative=1e-10)
    rows=[]
    for z,c in enumerate([1.,.65,.4,.2,.1,.03]):
      # diagnostic shocks multiply all verified residual trial variances.
      tau=np.r_[t, t[-1]+1.e-7] if False else t
      beta=np.r_[b[1:]*c,.74]
      a=A.trial(tau,beta,B,saveas='flag'+k+'_'+str(z))
      rows.append(dict(change=c,result=a))
      log('final',k,s,c,*np.round(a['last'],8))
      (out/('target168_rough_flag_'+k+'.json')).write_text(json.dumps(dict(scope=__doc__,s=s,C=B,par=A.par,values=rows),indent=2)+'\n')
if __name__=='__main__':
    with threadpool_limits(1):
        for a in sys.argv[1:]:
            if a in ('a','b','c','d'):
                n,g={'a':(225,.022),'b':(404,.015),'c':(227,.03),'d':(279,.004)}[a]
                s=[.233,.267,.2857,.218];la=.089
                z=prices(n,s,g,la)
                (out/('target168_rough_flag_prices_'+a+'.json')).write_text(json.dumps(dict(N=n,s=s,gamma=g,la=la,curves=z),indent=2)+'\n')
            else:run(a)
