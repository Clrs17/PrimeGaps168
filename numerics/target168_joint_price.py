"""Joint_design: varying inner endpoints and the hypothetical mixed square price
on a common finite grid. Diagnostics only. No coverage claim."""
from target168_joint_limit import *
def experiment(key):
 n=int(key)
 J,S,cs,L,beta,grid=[
 (650,.286,[0,9,-101],7,[.758187,.53,.38,.28],[.2575,.259,.260,.261,.26248,.263,.264,.26484]),
 (1250,.286,[0,9,-101],7,[.758187,.665,.55,.5,.465,.40,.362,.3,.27,.25],[.26248,.26484]),
 (1100,.276,[0,9,-101],7,[.758187,.55,.44,.35,.25],[.259,.26248,.26484]),
 (855,.294,[0,9,-101],7,[.758187,.55,.44,.35,.25],[.259,.26248,.26484]),
 (855,.303,[0,9,-101],7,[.758187,.55,.44,.35,.25],[.259,.26248,.26484])][n]
 A=Bound(J,S,cs,L,relative=1e-10)
 rows=[]
 for b in beta:
    for X in grid:
        row=A.trial(.52968,X,b,evals=15 if n==0 else 24,cap=200,saveas='tune'+key+'_'+str(int(X*1e5))+'_'+str(int(b*1e5)))
        rows.append(row)
        (out/('target168_joint_price_'+key+'.json')).write_text(json.dumps(dict(scope=__doc__,par=A.par,values=rows),indent=2)+'\n')
class Bound(Quick):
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
      d=np.maximum(pool(low,high),np.max(D)/(np.max(D)+cap))
      w=U-(d@A+((1/d-1)*D)@B)
      uncon=g@U;real=g@w
      rows.append([val,uncon,real,float(sum(g)),np.min(d),np.max(d)])
      if i in (0,1,5,evals):log('step',T,X,i,*[round(f,9) for f in rows[-1][:3]])
      if i>1 and real-rows[-2][2]<2e-8:break
    if saveas:np.savez(temp/(saveas+'.npz'),theta=self.vec(v),P=self.P,g=g,w=w,v=v,d=d)
    return dict(T=T,X=X,beta=beta,cap=cap,initial=rows[0],last=rows[-1],history=rows)
if __name__=='__main__':
  with threadpool_limits(1):
    np.random.seed(1533)
    for f in sys.argv[1:]:experiment(f)
