"""Re-audit the original 37-coordinate grids with the true second period.

See target168_switch_period.md and target168_switch_postaudit.md.
All computations below are in integer millionths, except the signed
numerical account which uses Fraction including outward rounding.
A failed sufficient test for an envelope is not a counterexample for a modulus.
"""
from pathlib import Path
from hashlib import sha256
from math import isqrt
from fractions import Fraction as F
from collections import Counter
import json
HERE=Path(__file__).resolve().parent
OUT=HERE/'results'
SRC={}
def get(key):
    p=OUT/('target168_'+key+'.json')
    SRC[p.name]=sha256(p.read_bytes()).hexdigest()
    return json.loads(p.read_bytes())

U=10**6
HALF=U//2
def gt(n,d=1):return n//d+1

def linear_condition(bounds,a,b):
    """Intersect integer endpoints with a*g+b>0."""
    lo,hi=bounds
    if a==0:return (lo,hi) if b>0 else (U,0)
    if a>0:return max(lo,gt(-b,a)),hi
    return lo,min(hi,(b-1)//(-a))

def wu_shared(t,d):
    # 10_preli lines 1121-1158. Eliminate the shared exponent alpha.
    # Each bound (a,b,c) denotes (a*gamma+b)/c.
    # alpha strictly greater than every lower, less than every upper.
    lower=[(0,0,1),(-17,13*t+27*d,5),(-44,144*t-56*U+95*d,8)]
    upper=[(-1,t,1),(-2,U,1),(-2,4*t-3*d,1),(-15,16*t+9*d,4)]
    bounds=(max(463500,gt(2*t+d-U),gt(4*t-2*U+3*d)),HALF)
    for p,r,s in lower:
        for a,b,c in upper:
            bounds=linear_condition(bounds,a*s-p*c,b*s-r*c)
    return bounds

def G(t,d,e,f):
    w=t-HALF
    return [k for k,z in zip(['G1','G2','G3'],[
       U-54*w-30*d,3*U-140*w-80*e,3*U-120*w-80*f]) if z>0]

def source(l,t,d,e,f):
    # Baseline inequalities are those of 10_preli 108, 225, 1030.
    w=t-HALF
    assert 0<d<=e<=f<U//4
    z={}
    if 34*w+14*d<U:z['B1']=(gt(27*w+15*d+3*U//2,5),HALF)
    if 34*w+14*e<U:z['B2']=(gt(28*w+16*e+U,4),HALF)
    if 36*w+24*f<U:
        z['B3']=(max(gt(24*w+16*f+U,4),gt(16*w+10*f)),HALF)
    z['I3']=(max(gt(6*w+6*f),gt(8*w+7*f),gt(3*U//2+20*w+16*f,5)),U-t-f-1)
    # Wu-Xi extraction. For t2,t3 use a conservative common lower
    # endpoint for the whole level cell, and constant spacing in t.
    if 4*l-2*HALF-4*f>0 and 16*l-15*HALF+5*f>0:
        z['Wu0']=(max(463500,gt(144*t-56*U+87*f,44),gt(4*t-2*U+3*f),
                      gt(20*t+22*f,24),gt(2*t+f-U)),HALF)
    # The dyadic t in the proof is the actual modulus level; choose alpha
    # locally with strict inequalities, i.e. by a compactness argument.
    L,H=wu_shared(t,f)
    # For the lower end of the level cell use smaller upper bounds
    # by 4(t-l), enough for all three t-dependent upper constraints.
    lower=[(0,0,1),(-17,13*t+27*f,5),(-44,144*t-56*U+95*f,8)]
    upper=[(-1,l,1),(-2,U,1),(-2,4*l-3*f,1),(-15,16*l+9*f,4)]
    for p,r,s in lower:
        for a,b,c in upper:
            L,H=linear_condition((L,H),a*s-p*c,b*s-r*c)
    z['Wu1']=(L,H)
    return {k:(x,y) for k,(x,y) in z.items() if x<=y}

def corrected(l,t,d,e,f):
    # True l = RQ^2 V/(c^2 ag) after Cauchy.
    # Single s0=1-t-gamma-2mu, double s0=max(0,1/2-gamma-2mu).
    z={}
    if l<=510000 or e+3>=20000:return z
    for k,lo,hi,dv in [('single',399990,460000,d+3),('double',460000,HALF,2*d+e+9)]:
        sig=e+3
        h=2*t-U+sig
        v=h+dv
        W=h+v
        if 3*h>=t:continue
        base=max(lo,gt(2*t+sig-U),gt(t+sig,2))
        # Direct |K| with H^2 for the frequency count.
        z['W_'+k]=(max(base,gt(2*t+sig+v+4*h,3)),hi)
        if l<=515000:continue
        beta=f+3
        z['S_'+k]=(max(base,gt(W+beta),gt(6*t+3*sig+10*v+7*h+3*beta,10)),hi)
    return {k:(x,y) for k,(x,y) in z.items() if x<=y}

def missing(iv,goal):
    # A strict guard at adjacent integer vertices does not by itself give
    # an interval. Merge intervals only when the real endpoints overlap.
    gaps=[]
    for a,b in sorted(iv.values()):
        if b<goal:continue
        if a>goal:gaps.append([goal,a])
        goal=max(b,goal)
    if goal<HALF:gaps.append([goal,HALF])
    return gaps

def scan(data):
    a=data['cut']-5
    counts=Counter()
    vals=[]
    stat={}
    for l,t,d,e,f in data['cells']:
        t=max(HALF+1,t)
        assert t<=539000
        tags=G(t,d,e,f)
        for k in tags:counts[k]+=1
        if tags:counts['G_union']+=1
        old=source(l,t,d,e,f)
        both={**old,**corrected(l,t,d,e,f)}
        goal=HALF if tags and data['cut']==400000 else a
        gaps1=missing(old,goal)
        gaps2=missing(both,goal)
        for tag,iv,gaps in [('paper',old,gaps1),('repaired',both,gaps2)]:
            if not gaps:counts[tag]+=1
            if goal<HALF and gaps:
                term=stat.setdefault(tag,{'lowest_level':l,'last_level':t,
                                        'top_edge':0,'longest':0,'cells':0})
                term['cells']+=1
                term['last_level']=t
                term['top_edge']=max(term['top_edge'],max(j for i,j in gaps))
                term['longest']=max(term['longest'],max(j-i for i,j in gaps))
        # Any prime-capped auxiliary S or Q has at least the indicated
        # Type-II requirement unless directly realized through G AND a
        # separate distribution for all remaining composite terms.
        if not gaps2 and not tags:counts['repaired_nonG']+=1
        vals.append([l,t,d,e,f,tags,gaps1,gaps2])
    info={k:data[k] for k in ['label','lo','hi','T','cut','ell','one_smooth']}
    info.update(n=len(vals),counts=dict(counts),uncovered=stat)
    print(info['label'],info['T'],len(vals),counts['G_union'],counts['paper'],counts['repaired'],stat.get('repaired'))
    return dict(info,cells=vals)

def upward(a):
    r=10**36
    return F(isqrt((r*r*a.numerator)//a.denominator)+1,r)

def budget(ac):
    rho=F('.2624989')
    fifth=get('three_rough_price')
    inc=get('incidence_price')
    ann=get('base_rollover_f3_strict')
    e9=get('base_transfer_f3_audit')
    pos=get('inherited_signal_f3_strict')
    neg=get('core_profile_inherited')
    bands=get('three_rough_bands')
    gram=get('gram_constraints')
    assert len(set([v['vector_sha256'] for v in [ac,fifth,inc,pos,neg,bands,gram]]+[ann['f3_sha256']]))==1
    assert ann['ninth_price_sha256']==SRC['target168_base_transfer_f3_audit.json']
    # Keep the discarded positive erased square for the ninth row.
    J=F(ac['J_upper'])
    assert J==F(inc['J'])==F(fifth['J'])
    Jann=F(ann['native_annulus_upper'])
    JDp=F(pos['enclosures']['0']['upper'])
    JDm=F(neg['rho_J_before_conditions_upper'])/rho
    E=F(e9['e9_upper'])
    Bcost=2*rho*E*upward(Jann+JDp+JDm)+rho*E**2
    Lcost=sum(F(inc[k]) for k in ['sharp','failed_first','failed_paired','paired_five_cross'])
    Mcost=sum(F(fifth[k]) for k in ['new_mixed_upper','new_failed_upper'])
    base=sum(F(v)*(1 if k in ['rho_W_native','rho_high_parent','D_plus_net','D_minus_net'] else -1)
           for k,v in ac['inner'].items())
    assert F('.00065669441306631')<base<F('.00065669441306633')
    tail=F(ac['end_fee'])
    bal=F(gram['balanced_square'])
    left=base-Bcost-Lcost-Mcost-tail
    Gtop=F(bands['bands']['167/625,1377/5000']['projected_upper'])
    generic=2*rho*upward(Gtop*J/F('.174'))
    balanced=2*rho*upward(Gtop*J*bal/(F('.49999')-F('.2754')))
    multiplier=2*rho*upward(Gtop*J)
    terminal=left/multiplier
    assert terminal>0
    values=dict(base=base,J=J,Jann=Jann,Dplus=JDp,Dminus=JDm,E9=E,Bcost=Bcost,Lcost=Lcost,
          Mcost=Mcost,tail=tail,left=left,Gtop=Gtop,one_block_ordinary=generic,
          one_block_balanced=balanced,coefficient=multiplier,sufficient_norm=terminal)
    for k,v in values.items():print(k,'%.16g'%float(v))
    return {k:str(v) for k,v in values.items()}

def active(tests):
    # Minimum target for the two-level (no T0) choice after the old charges.
    # The lower published grid starts at .26700 and may be restricted
    # to .26720. At the old low cut we only require Pi-S1, and do not
    # need distribution of Pi by itself.
    out=[]
    for i in [4,5,7,8]:
        x=tests[i].copy()
        if i==4:
            for l,t,d,e,f in x['cells']:
                assert not missing(source(l,max(500001,t),d,e,f),399995)
            name='positive_inner'
        elif i==5:
            x.update(label='lower_paid',lo=267200,cut=407800)
            name='low'
        elif i==7:name='first'
        else:name='second'
        I,a=x['one_smooth'],x['cut']
        m=(3*a-U)//2+10 if not x['ell'] else x['ell']+2*a-U+10
        assert 2*U>3*a+2*I and m<=119000
        for l,t,d,e,f in x['cells']:
            t=max(500001,t)
            assert t+a<U and 2*I>500000+7*(t-500000)+4*d
            if t<526000:
                assert d<=12000 and e<=20000
            else:
                assert d<=5000 and e<=d+1900
                assert 41*U>71*max(t,532000)+6*d+26*m
        y=scan(x)
        if i==4:
            assert not y['uncovered']
        assert all(len(row[-1])<=1 and (not row[-1] or row[-1][0][0]==a-5)
                   for row in y['cells'])
        y.update(name=name,max_short=m)
        out.append(y)
    return out

def main():
    r=get('switch_rectangle')
    w=get('switch_widths')
    ac=get('switch_account')
    tests=[*r['high'],*w['rows'][:2],ac['least_cut'],*w['rows'][2:]]
    res=[scan(row) for row in tests]
    selected=active(tests)
    book=budget(ac)
    assert all(len(row[-1])<=1 and (not row[-1] or row[-1][0][0]==grid['cut']-5)
               for grid in res for row in grid['cells'])
    out=dict(status='F3_CONDITIONAL_REPLAY_CORRECTED_PERIOD_UNRESOLVED_BILINEAR',vector_sha256=ac['vector_sha256'],
         cell_order=['lower','level_upper','d','e','f','primes','published_gaps','repaired_gaps'],
         grids=res,selected=selected,book=book,sha256=SRC,script=sha256(Path(__file__).read_bytes()).hexdigest())
    (OUT/'target168_switch_postaudit.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
