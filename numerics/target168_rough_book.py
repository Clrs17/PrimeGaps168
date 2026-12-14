"""Conditional 37-owner numerical ledger, same witness and physical units.
Recheck all charges from outward component endpoints with integer arithmetic.
This checks the linkage and the scalar operations. It does not derive the
input integral bounds, the distribution theorems, or a theorem on prime gaps.
Run from the project root without -O. See target168_20261213_audit.md.
"""
from pathlib import Path
from fractions import Fraction as Q
import json, hashlib, math, sys
if not __debug__:raise RuntimeError('assertions must be enabled')
D=Path(__file__).resolve().parent
P=D/'results'
U=10**12
M=10**6
verified={}
def digest(f):
    h=hashlib.sha256(f.read_bytes()).hexdigest()
    verified[str(f.relative_to(D)).replace('\\','/')]=h
    return h
def deps(r):
    for name,h in r.items():
        f=D/name
        if not f.exists():f=P/name
        assert digest(f)==h,name
def read(s):
    f=P/('target168_'+s+'.json')
    digest(f)
    o=json.loads(f.read_bytes())
    for z in ('inputs','source','deps'):
        if z in o: deps(o[z])
    return o
def rootceil(q):
    a=math.isqrt(math.floor(q))
    z=a+int(a*a<q)
    assert (z-1)**2<q<=z*z
    return z
def shape(h):
    assert h['unit']==U
    for x in h.values():
        if isinstance(x,list):assert len(x)==2 and 0<=x[0]<=x[1]<=x[0]+1
def main():
    digest(Path(__file__).resolve())
    w=read('rough_witness_2')
    assert verified['results/target168_rough_witness_2.json']=='238994f35bae9c1eafb4a3d1ec041b7515af8ead32f2bc5c60ec559a17cdeb87'
    assert (w['m'],w['J'],w['X'],w['cap'],w['r_s'],w['r_l'],w['r_inner'],w['gamma'],w['step'])==(
        20,1421,262480,149900,208000,89000,237000,4000,20)
    assert w['scale']==2**42 and w['op']==2**28
    assert len(w['price'])==1446 and min(w['price'])>0 and w['price']==sorted(w['price'],reverse=True)
    # The exact address maps in Target168RoughWitness and RoughPrice.
    p=w['price']
    delta=[max(0,x-y) for x,y in zip(p,p[1:])]+[max(0,p[-1]-1)+1]
    assert all(sum(delta[i:])==p[i] for i in range(1446))
    assert all(max(w['T'][:i+1])==r for i,r in enumerate(w['T']))
    assert all(max([0]+w['b'][1:i+1])==r for i,r in enumerate(w['b']))
    assert len(w['p0'])==1 and len(w['p0'][0])==9 and all(len(q)==1422 for q in w['p0'][0])
    assert len(w['theta'])==1422 and all(len(q)==9 for q in w['theta'])
    J=w['J'];d=10*w['m'];S=(J+37)*d
    assert S==291600 and S<2*w['cap'] and S+w['r_s']<500000 and w['X']+w['r_inner']<500000
    assert S-d-w['X']==len(w['price'])*w['step']
    low=read('rough_low_8');high=read('rough_high_6');g=read('gateaudit')
    deps({'target168_rough_low.py':low['sha256']})
    assert len(low['rows'])==5 and len(high['rows'])==12
    R=low['rows']+high['rows']
    assert w['T']==[2*w['X']]+[r['T'] for r in R]
    assert w['b']==[0]+[r['b_upper_1e8'] for r in R]+[100*(M-w['r_inner'])]
    assert w['T']==sorted(set(w['T'])) and w['b']==sorted(w['b'])
    assert high['s']==w['r_s'] and Q(high['gamma'])==Q(w['gamma'],M)
    by={r['H']:r for r in g['rows']}
    assert g['scale']==M and len(by)==len(g['rows'])
    assert by[w['T'][0]]['a']==400000
    used=[by[t] for t in w['T']]
    reserved=read('gateaudit_reserved')
    deps(reserved['sha256'])
    assert reserved['scale']==M and len(reserved['rows'])==len(by)
    re={r['H']:r for r in reserved['rows']}
    assert set(re)==set(by)
    for a in used:
        e=re[a['H']]
        assert e['cut']==a['a'] and all(e[k]==a[k] for k in ('u','I','sigma'))
        assert e['extra_S']>0 and e['extra_third']>300000 and Q(e['max_extra'])<0
        assert a['min_TypeII_guard']>0 and a['third_target_lower']>300000 and Q(a['max_power'])<0
        assert M-2*a['a']>w['r_l']
    for i,r in enumerate(R):
        a=by[r['T']]
        if i<5:
            assert all(Q(r[k])*M==a[k] for k in ('a','I'))
            assert Q(r['s'])*M==w['r_s'] and Q(r['gamma'])*M==w['gamma']
            assert 2*a['u']>=3*a['a']-M
            t=Q(r['four_upper_1e12']+r['five_upper_1e12'],U)
        else:
            assert all(r[k]==a[k] for k in ('a','I','u'))
            assert [p['k'] for p in r['pieces']]==list(range(2,1+M//(M-2*a['a'])))
            t=Q(sum(p['cost_1e14'] for p in r['pieces']),10**14)
            assert t==Q(r['R'])
        assert 0<=t and Q(r['b_upper_1e8'],10**8)>=t/(1+t)
    base=read('rough_base_2')
    shape(base)
    assert base['precision']==160 and base['version']=='0.9.0'
    full=base['num'][0]-base['den'][1]
    assert full==1373198508 and base['den'][0]>0
    tiny=read('rough_tiny_2')
    assert tiny['precision']==128 and tiny['version']=='0.9.0'
    q=lambda j: Q(9,1000)*Q(5,6)**j
    assert q(45)<q(44)<Q(3,M)<=q(43) # one extra gate was charged
    assert [(p['first'],p['last']) for p in tiny['groups']]==[(1,1),(2,2),(3,45)]
    assert all(Q(p['max_b'])==q(p['first']) for p in tiny['groups'])
    tf=sum(p['upper_1e18'] for p in tiny['groups'])
    H=Q(tf,10**18)
    C=Q(M-w['gamma'],w['r_s'])+Q(w['gamma'],w['r_l'])
    tinyroot=rootceil(4*U*37*Q(S,M)*base['den'][1]*C*H)
    tinycost=math.ceil(U*H)+tinyroot
    assert tinycost>=tiny['charge_upper_1e12']
    cuts=[(47000,178000,34),(33000,191900,29),(18000,212900,28),(9000,235400,28)]
    large=[]
    for i,(b,T,width) in enumerate(cuts):
        r=read('rough_tail_2_'+str(i))
        shape(r)
        assert r['precision']==104 and r['version']=='0.9.0'
        assert (r['b'],r['T'],r['block'])==(b,T,width) and b%d==0
        m=J//(b//d)
        assert r['M']==m and r['B']==(J+m+width-1)//width+m+1 and r['W']==T//(d*width)+1
        I,Jb,K,F=[r[z][1] for z in ('den','inner','marked','neg')]
        bias=rootceil(4*m*I*K)
        neg=math.ceil(Q(2*m*I*F,U))
        total=Jb+bias+neg
        assert total>=r['charge'][1] and bias>=r['bias'][1] and neg>=r['negative_square'][1]
        large.append(dict(b=b,I=I,J=Jb,K=K,m=m,negFactor=F,bias=bias,neg=neg,
                     expanded=total,combined=r['charge'][1]))
    tails=sum(r['expanded'] for r in large)
    net=full-tinycost-tails
    combined=full-tiny['charge_upper_1e12']-sum(r['combined'] for r in large)
    assert combined>=net>0
    sparse=read('rough_sparse')
    assert sparse['unit']==U and sparse['precision']==160
    sparse_ledger={}
    for r in sparse['rows']:
        ix=r['indices']
        assert ix==sorted(set(ix)) and ix[0]==0
        assert r['T']==[w['T'][i] for i in ix]
        assert r['b']==[w['b'][i] for i in ix]+[w['b'][-1]]
        assert r['den']==base['den'] and r['gap_floor']==r['num'][0]-base['den'][1]
        sparse_ledger[r['tag']]=dict(levels=r['T'],gap=r['gap_floor'],
            net=r['gap_floor']-tails-tinycost,max_tri_T=r['max_tri_T'],max_tri_a=r['max_tri_a'])
    assert sparse_ledger['uniform']['net']>0 and sparse_ledger['six']['net']>0
    data=dict(scope=__doc__,unit=U,num_lower=base['num'][0],den_upper=base['den'][1],
       uncut=full,levels=w['T'],tiny_mass_upper_1e18=tf,tiny_C=str(C),tiny_bias=tinyroot,
       tiny_expanded=tinycost,tiny_combined=tiny['charge_upper_1e12'],cuts=large,
       large_expanded=tails,total_expanded=tails+tinycost,net_expanded=net,
       net_combined=combined,net_over_D_lower=str(Q(net,base['den'][1])),
       max_power=str(max(Q(v['max_power']) for v in used)),
       max_reserved=str(max(Q(re[v['H']]['max_extra']) for v in used)),
       subsets=sparse_ledger,deps=verified)
    (P/'target168_rough_book.json').write_bytes((json.dumps(data,indent=2)+'\n').encode())
    print(full,tinycost,tails,net,combined)
if __name__=='__main__':main()
