"""Recompute selected nested families without changing F, any outer price,
a cutoff or an E_i. All large gate charges still apply since only 0<r_i<=1
is used on inner points, and w_- on outer points has not changed.
This script checks N, D and the matching of filters, not analytic hypotheses.
See target168_20261213_audit.md. Run with python-flint 0.9.0."""
import target168_rough_base as a
from fractions import Fraction as Q
choices={'six':[0,3,5,9,13,17],
         'short':[0,2,3,4,5,8,10,17],
         'short7':[0,2,3,5,8,10,17],
         'uniform':[0,2,3,4,5,7,8,9,10,15,16,17],
         'stop536':[i for i in range(17)],
         'stop535':[i for i in range(16)],
         'noHighR':[0,1,2,3,4,5,15,16,17]}
def main():
    a.ctx.prec=160
    A=a.Witness('2')
    T,b=A.w['T'],A.w['b']
    D=sum(A.gram(37,A.mu,A.theta))
    G=A.gram(36,A.mu,A.E)
    _,W=A.prices()
    m=A.w['X']//10
    g=a.out/'target168_gateaudit.json'
    gates={r['H']:r for r in a.json.loads(g.read_bytes())['rows']}
    high=a.json.loads((a.out/'target168_rough_high_6.json').read_bytes())['rows']
    fees= a.out/'target168_rough_base_2.json'
    assert a.rg(D)==a.json.loads(fees.read_bytes())['den']
    rows=[]
    for tag,ix in choices.items():
        assert ix==sorted(set(ix)) and ix[0]==0
        A.w['T']=[T[i] for i in ix]
        A.w['b']=[b[i] for i in ix]+[b[-1]]
        avg,L=A.prices()
        assert len(L)==len(W)
        assert all(0<z and (z<1 or z.overlaps(a.arb(1))) for z in L[:m+1])
        assert all(z.overlaps(u) and z<0 for z,u in zip(L[m+1:],W[m+1:],strict=True))
        N=36*A.h*sum(a.vecprod(avg,G))
        tri=[i for i in ix if i<6 or high[i-6]['weight'][4]!=0]
        hi=max(gates[T[i]]['a'] for i in tri)
        rows.append(dict(tag=tag,indices=ix,T=A.w['T'],b=A.w['b'],den=a.rg(D),num=a.rg(N),
             gap_floor=a.bfloor(N)-a.bceil(D),max_tri_T=T[max(tri)],max_tri_a=hi,
             needs_wide_three=(7*hi>=3000000),max_tri_u=max(gates[T[i]]['u'] for i in tri),
             max_tri_power=str(max(Q(gates[T[i]]['max_power']) for i in tri))))
        a.log(tag,ix,a.rg(N),hi)
    data=dict(scope=__doc__,precision=a.ctx.prec,version=a.flint.__version__,unit=10**12,
         rows=rows,deps=a.src([__file__,a.__file__,g,fees]+A.dep))
    (a.out/'target168_rough_sparse.json').write_bytes((a.json.dumps(data,indent=1)+'\n').encode())
if __name__=='__main__':main()
