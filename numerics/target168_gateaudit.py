"""Exact affine audit for the changing 37-owner erasure thresholds.
See target168_gateaudit.md. Does not certify the three analytic theorems.
Use the named rough_flag table, recording both old and corrected .53250 cuts.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import itertools, ast, json
import target168_switch_postaudit as p
import target168_switch_sixth_audit as g
ROOT=Path(__file__).resolve().parent
FLAG=ROOT/'target168_rough_flag.py'
U=10**6
def load():
    rows=[(524960,400000,100010,345000)]
    raw=FLAG.read_text(encoding='utf8').split('rows=',1)[1].split('curves=',1)[0].strip()
    seen={524960}
    for row in ast.literal_eval(raw):
        H,a,m,I=tuple(int(F(str(y))*U) for y in row)
        assert H not in seen
        seen.add(H)
        if H==532500 and m==122800:m=122700
        rows.append((H,a,m,I))
    return rows

def audit(H,a,m,I,cap=150000):
    assert H>=524960 and H<=538650 and a>=400000 and a<=454820
    assert a>=4*H-1700000+160
    assert a+H+4<U and 2*I>500000+7*(H+4-500000)+12
    assert 26*m+71*(H+4)+18<41*U
    s=(U-4*m+5*H+6)//12
    assert 260800<=s<=273000 and (499986-s)*7>6*m and 0<=m<=129485
    worst=None
    for l in [499986,H]:
        d=F(H-l,3)+4
        for q0,v0,m0,e0 in itertools.product((l,l+4),(s-d,s),(0,m),(F(0),F(H-l,2)+4,s+F(6*m,7)+cap-l+4)):
            q,v,u,e=[F(h,U) for h in [q0,v0,m0,e0]]
            vals=[(u+3*q+F(s,U))/2-1,u+3*q/2-1]+g.powers(q,u,v,e)
            if worst is None or max(vals)>worst[0]:
                worst=(max(vals),vals.index(max(vals)),l,str(q),str(v),str(u),str(e))
    assert worst[0]<0,(H,a,m,I,worst)
    # Independent exact check in unit cells. Only B1 and S, never B2/I3/Wu.
    gg=aa=99*U
    low=high=0
    for l in range(499986,H+1):
        t=max(500001,l+4)
        d,e,f=[(H-l+j-1)//j+3 for j in (3,2,1)]
        if l<=515000:
            w=t-500000
            gap=min(U-34*w-14*d,5*(a-7)-27*w-15*d-1500000)
            assert gap>0,(l,t,d,e,f,gap)
            gg=min(gg,gap)
            low+=1
        else:
            high+=1
            for branch,gma,excess in [('single',a-7,d+3),('double',460000,2*d+e+9)]:
                sig=e+3
                h=2*t-U+sig
                v=h+excess
                beta=f+3
                gap=min(20000-sig,t-3*h,U-2*t+gma-sig,2*gma-t-sig,gma-h-v-beta,
                        10*gma-6*t-3*sig-10*v-7*h-3*beta)
                assert gap>0,(l,t,d,e,f,gap)
                gg=min(gg,gap)
                aa=min(aa,gma-h-v-2)
    assert aa>=300000
    return {'H':H,'a':a,'u':m,'I':I,'sigma':s,
            'low_B1_cells':low,'high_S_cells':high,'min_TypeII_guard':gg,'third_target_lower':aa,
            'max_power':str(worst[0]),'corner':worst[1:]}
def main():
    rows=[audit(*r) for r in load()]
    res={'status':'GATE_150_300_B1_AND_TRUE_PERIOD_S_SIXTH_PARAMETER_CHECK',
         'scale':U,'inputs':{p.name:sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),FLAG,Path(g.__file__)]},
         'rows':rows}
    f=ROOT/'results'/'target168_gateaudit.json'
    f.write_text(json.dumps(res,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
    for r in rows: print(r['H'],r['sigma'],r['min_TypeII_guard'],r['third_target_lower'],r['max_power'])
    print('cells',sum(r['low_B1_cells']+r['high_S_cells'] for r in rows))
if __name__=='__main__':
    main()
