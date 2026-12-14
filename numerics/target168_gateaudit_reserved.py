"""Exact extra checks for the reserved marker in target168_gateaudit.md §5.
The .366 upper gate uses p <= .09150 and the coupled condition B <= .30+p.
B1, the other half of S and the other sixth-moment vertices are in target168_gateaudit.py.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import itertools, json
import target168_switch_sixth_audit as g
import target168_gateaudit as a
ROOT=Path(__file__).resolve().parent
U=10**6
def extra(H,cut,u,I):
    base=a.audit(H,cut,u,I)
    s=base['sigma']
    assert 260800<=s<=273000
    guard=third=U
    for l in range(515001,H+1):
        t=l+4
        d,e,f=((H-l+j-1)//j+3 for j in (3,2,1))
        for gma,excess in [(cut-7,d+3),(460000,2*d+e+9)]:
            sigma=e+3
            h=2*t-U+sigma
            v=h+excess
            alt=10*gma-6*t-6*sigma-7*v-4*h-3*(f+91600+3)
            guard=min(guard,alt)
            third=min(third,gma-sigma-91600-2)
    assert third>=300000 and guard>0
    umi=min(F(u),F(7*(366000-s),6))
    worst=None
    for l in (499986,H):
        d=F(H-l,3)+4
        # Extra loss only when the second target Y is below .366-s.
        E2=457500+6*umi/7-l+4
        for q0,v0,m0,e0 in itertools.product((l,l+4),(s-d,s),(0,umi),(F(0),E2)):
            q,v,m,e=[F(w,U) for w in [q0,v0,m0,e0]]
            vals=[(m+3*q+F(s,U))/2-1,m+3*q/2-1]+g.powers(q,m,v,e)
            if worst is None or max(vals)>worst[0]:
                worst=(max(vals),vals.index(max(vals)),l,str(q),str(v),str(m),str(e))
    assert worst[0]<0
    return dict(H=H,cut=cut,u=u,I=I,sigma=s,extra_S=guard,
        extra_third=third,low_short=str(umi/U),max_extra=str(worst[0]),corner=worst[1:])
def main():
    rows=[extra(*r) for r in a.load()]
    res=dict(status='GATE_366_RESERVED_MARK_EXTRA_PARAMETERS',scale=U,rows=rows,
             sha256={v.name:sha256(v.read_bytes()).hexdigest() for v in [
                 Path(__file__), Path(a.__file__),Path(g.__file__),a.FLAG]})
    out=ROOT/'results'/'target168_gateaudit_reserved.json'
    out.write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')
    print(min(r['extra_S'] for r in rows),min(r['extra_third'] for r in rows),
          max(F(r['max_extra']) for r in rows))
if __name__=='__main__':main()
