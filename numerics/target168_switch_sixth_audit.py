"""Lower three-smooth powers and A4 elimination for the actual switches.
See target168_switch_sixth_audit.md. Q's low G1 cells require the extra test.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import itertools,json
OUT=Path(__file__).resolve().parent/'results'
def load(s):return json.loads((OUT/f'target168_{s}.json').read_text())
def powers(q,m,v,e):
 u=q-v;h=u-v;k=1+u-2*q-m
 ds=[2*m-k-2*h,2*m-v-2*h,m-k-h,2*m-k-h+(k-u)/2]
 ds.extend(j+n for j in (m,2*m-u/3+(e-6*m/7)/3) for n in ((v-2*k)/3,(k+u-v)/3))
 return [q-F(1,2)-v/4+(2*m+b+z)/12 for b in (0,2*m-v) for z in ds]

def main():
 a,b=load('switch_widths'),load('switch_rectangle')
 assert a['vector_sha256']==b['vector_sha256']
 low=[]
 for row in a['rows']+b['high']:
  assert row['status']=='pass'
  need=[]
  for cell in row['cells']:
   l,t,d,e,f=cell
   G1=54*(max(t,500001)-500000)+30*d<999990
   if t<526000 and (not G1 or row['label'] in ('inner','second')):
    need.append(cell)
    assert l>=499980 and d<=12000 and e<=20000
  assert (3*row['cut']-1000000)//2+10<=119000
  low.append(dict(label=row['label'],num=len(need),d=max(c[2] for c in need),e=max(c[3] for c in need)))
 z=F('.526')
 mmax=F('.119')
 S=F('.272')
 corners=[]
 for q,m,v,e in itertools.product((F('.49998'),z),(F(0),mmax),(F('.26'),S),(F(0),F('.02'))):
  L=[(m+3*q+S)/2-1,m+3*q/2-1]+powers(q,m,v,e)
  assert q-S>6*m/7
  assert max(L)<-F('.00619')
  corners.append(dict(q=str(q),m=str(m),v=str(v),e=str(e),powers=list(map(str,L))))
 print(low)
 print('upper',max(F(v) for r in corners for v in r['powers']))
 sources=[Path(__file__),OUT/'target168_switch_rectangle.json',OUT/'target168_switch_widths.json',
          OUT.parents[2]/'external/prime-gaps-176-source/80_proof.tex']
 data=dict(status='F3_LOWER_SIXTH_CELLS_NO_A4',vector_sha256=a['vector_sha256'],low=low,
           corners=corners,sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in sources})
 (OUT/'target168_switch_sixth_audit.json').write_text(json.dumps(data,indent=1)+'\n')
if __name__=='__main__':main()
