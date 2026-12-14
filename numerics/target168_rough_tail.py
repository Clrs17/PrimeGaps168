"""Arb certificate for each large-fragment cut of the same F3 mother.
See target168_rough_tail.md. All row/label indices are actual upper covers.
Kronecker substitution is injective on the needed monomials, no cyclic padding.
"""
from target168_rough_base import *
# Units for b and threshold in millionths. Last value is number of owner cells per grade.
GATES=[(47000,178000,34),(33000,191900,29),(18000,212900,28),(9000,235400,28)]
def table(A,b,Bw):
    d=10*A.m
    assert b%d==0 and b<A.c
    lo=b//d
    N=A.N;J=A.J
    m=J//lo
    base=(J+m+Bw-1)//Bw+m+1
    assert m<=37
    # For k selected marks at bin indices j_h with sum r, any owner cell j
    # has r <= j. The selected total is at most (r+k)*h.
    c=A.c
    r=arb_poly([(arb(min(c,(j+1)*d))/max(b,j*d)).log() if (j+1)*d>b and j*d<c else arb(0)
              for j in range(N)])
    M=[[arb(0) for _ in range(base)] for j in range(N)]
    M[0][0]=arb(1)
    C=arb_poly([1])
    for k in range(1,m+1):
        C=(C*r).truncate(N)*(arb(1)/k)
        for j in range(lo*k,N):M[j][(j+k+Bw-1)//Bw]+=C[j]
    for j in range(1,N):
        for f in range(base):M[j][f]+=M[j-1][f]
    return M,m,base
def tail(k,num):
    A=Witness(k)
    assert A.F==1
    b,T,bw=GATES[num]
    d=10*A.m
    C,m,B=table(A,b,bw)
    h=A.h
    N=A.N;J=A.J
    W=T//(d*bw)+1
    assert 0<W<B
    L=N*B
    M=m
    log('start',num,b,T,bw,m,B,W,L)
    # Maximum negative price within each retained block (i+36)h.
    _,phys=A.prices()
    q=[]
    neg=arb(0)
    for Y in range(N):
       u=(Y+36)*A.m
       z=u*10
       bound=arb(0).max(-phys[u])
       q.append(arb(1).max(bound**2))
       # for any y in that block, S-y-b <= S-Y*h-b.
       neg=neg.max(bound*h*max(0,J+37-Y-b//d))
    # For a good retained vector which is altered by an inserted owner,
    # that owner has positive grade. Integrate its possible cells first.
    Z=[[arb(0) for _ in range(B)] for _ in range(N)]
    for j in range(N):
        run=arb(0)
        for g in range(B-1,0,-1):
            run+=C[j][g]
            Z[j][g]=run
            if j:Z[j][g]+=Z[j-1][g]
    useD=[];useG=[];useV=[]
    for y in range(N):
        for g in range(B):
            e=B*y+g
            if g>=W:useD.append((y,e))
            if g>=W:useG.append((y,e))
            f=max(1,W-g)
            if (J-y)*d>=b and f<B and not Z[J-y][f].is_zero():
                useV.append((y,e,Z[J-y][f]*h*q[y]))
    p=A.P[0]
    def poly(a,c):
        entries=[]
        for j in range(N):
            r=a[j]*c[j]
            entries.extend(w*r for w in C[j])
        return arb_poly(entries)
    left=[poly(a,p[0]) for a in p]
    H=left[0]
    d34=cutpower(H,34,L)
    d35=(d34*H).truncate(L);d36=(d35*H).truncate(L)
    valD=arb(0);valG=arb(0);valK=arb(0)
    log('powers',len(useD),len(useV))
    for s in range(A.L):
        for t in range(s+1):
            if not t:
                P=left[s]
                g37=(d36*P).truncate(L)*37
                g36=(d35*P).truncate(L)*36
            else:
                P=(poly(p[s],p[t])*H).truncate(L)
                LR=(left[s]*left[t]).truncate(L)
                g37=(d35*(P+LR*36)).truncate(L)
                g36=(d34*(P+LR*35)).truncate(L)
            scale=1 if s==t else 2
            wd=vecprod(A.theta[s],A.theta[t])
            wg=vecprod(A.E[s],A.E[t])
            valD+=scale*sum((wd[y]*g37[e] for y,e in useD),arb(0))
            valG+=scale*sum((wg[y]*g36[e] for y,e in useG),arb(0))
            valK+=scale*sum((wg[y]*g36[e]*u for y,e,u in useV),arb(0))
        log('pass',num,s,str(valD)[:55])
    valG*=36*h
    valK*=36*h
    assert valD>0 and valG>0 and valK>0
    bias=2*(valD*valK*M).sqrt()
    negcost=2*neg*M*valD # at most two thresholds with b < S-X
    total=valG+bias+negcost
    doc=dict(scope=__doc__,precision=ctx.prec,version=flint.__version__,b=b,T=T,block=bw,
        M=M,B=B,W=W,unit=10**12,den=rg(valD),inner=rg(valG),marked=rg(valK),
        neg=rg(neg),bias=rg(bias),negative_square=rg(negcost),charge=rg(total),
        deps=src([__file__,here/'target168_rough_base.py']+A.dep))
    path=out/('target168_rough_tail_'+k+'_'+str(num)+'.json')
    path.write_text(json.dumps(doc,indent=1)+'\n')
    log('end',num,valD,valG,valK,neg,total)
if __name__=='__main__':
    ctx.prec=104
    for j in sys.argv[1:]:tail('2',int(j))
