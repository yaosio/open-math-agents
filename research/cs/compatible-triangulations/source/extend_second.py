# Generate all second interior extensions of just the min-overlap n=10 seeds.
from extend_order_types import *
from math import lcm
R=json.load(open(p/'extension_records.json'))
ids=set()
for line in open(p/'extension_min.log'):
 if line.startswith('PAIR'):
  _,i,j=line.split();ids.add(int(i));ids.add(int(j))
ids=sorted(ids);records=[];t=time.perf_counter()
def pts(i):
 r=R[i];q=F(*r['x']),F(*r['y']);l=lcm(q[0].denominator,q[1].denominator)
 return [(u*l,v*l) for u,v in base(r['base'])]+[(int(q[0]*l),int(q[1]*l))],l
with open(p/'extension11_chirotopes.txt','w') as f:
 for i in ids:
  P,l=pts(i);Q=extension(P);seen=set()
  for q in Q:
   s=signword(P+[q])
   if s in seen:continue
   seen.add(s);f.write(s+'\n')
   records.append({'base10':i,'x':[q[0].numerator,q[0].denominator],'y':[q[1].numerator,q[1].denominator],'scale':l})
  print(i,'cells',len(Q),'unique',len(seen),'time',time.perf_counter()-t,flush=True)
(p/'extension11_records.json').write_text(json.dumps(records));print('TOTAL',len(records))
