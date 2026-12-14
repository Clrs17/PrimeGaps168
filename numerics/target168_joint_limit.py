"""Grid convergence of joint_design §6 before projections. Floating only."""
from target168_joint_slot import *
class Quick(Slot):
    def gram(self,k):
        G=np.empty((self.J+1,self.R,self.R))
        for i in range(self.F):
          for j in range(i+1):
            a=self.P[i];b=self.P[j]
            vv=a[0]*b[0]
            D=vv.copy()
            for u in range(k-3):D=self.conv(D,vv)
            A=self.conv(D,vv)
            left=[p*b[0] for p in a]
            right=[self.conv(D,p*a[0]) for p in b]
            for s in range(self.L):
                for t in range(self.L):
                    x=i*self.L+s;y=j*self.L+t
                    if x<y:continue
                    G[:,x,y]=G[:,y,x]=self.conv(A,a[s]*b[t])+(k-1)*self.conv(left[s],right[t])
        return G
def run(f):
    i=int(f)
    J=[850,1600,2700,1600,1300,2700,1250,1750][i]
    S=[.286,.286,.286,.28,.286,.286,.276,.276][i]
    A=Quick(J,S,[0,9,-101] if i not in (4,5) else [4],7 if i not in (4,5) else 10,relative=1e-10)
    first=A.par
    rows=[]
    for T in [.52968,.53068,.53168]:
        row=A.trial(T,.26248,evals=22,cap=200,saveas='lim'+f+'_'+str(int(T*100000)))
        v=np.load(temp/('lim'+f+'_'+str(int(T*100000))+'.npz'))['v']
        b=A.vec(v)
        row['norm']=float(np.sum(b*operate(A.D,b)))
        log('norm',row['norm'])
        rows.append(row)
        (out/('target168_joint_limit_'+f+'.json')).write_text(json.dumps(dict(scope=__doc__,par=first,values=rows),indent=2)+'\n')
if __name__=='__main__':
 with threadpool_limits(1):
    np.random.seed(144)
    for f in sys.argv[1:]:run(f)
