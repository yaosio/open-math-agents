"""Classify first deviation from disjoint-pair opening for optimal
15-key median selection (27 comparisons). Local checks only.
An optimal 28-tree for16 projects to an optimal15 tree after forcing
a maximum; usable move exclusions transfer through tight cuts."""
from projection_bound import add,below,static
from disk_oracle import normalize
from max_deletion_constraints import lb
from multi_cut_constraints import constraints
from backward_contracts import U
import json,collections,time
U0=U()
for P,k,v,s in json.load(open('combined-upper.json'))+json.load(open('checkpoint-round2-upper.json')):U0.insert(tuple(P),k,v,s)
P=(0,)*15
t=time.time();D=[]
for p in range(1,8):
 P=add(P,2*p-2,2*p-1);k=8;b=27-p-1
 pairs=[]
 if p>=2:pairs.extend([('lower-lower',0,2),('cross',0,3)])
 if 2*p<15:pairs.append(('lower-singleton',0,2*p))
 if 2*p+1<15:pairs.append(('matching',2*p,2*p+1))
 for tag,x,y in pairs:
  results=[]
  for a,c in [(x,y),(y,x)]:
   Q,j=normalize(add(P,a,c),k)
   lo=max(static(Q,j),lb(Q,j));up=U0.get(Q,j)[0]
   r=constraints(Q,j,b,3)
   status='NO' if lo>b or r[0]=='reject' else 'YES' if up is not None and up<=b else 'UNKNOWN'
   results.append({'status':status,'lo':lo,'up':up,'P':Q,'k':j,'b':b})
  print('pairs',p,tag,[r['status'] for r in results],[(r['lo'],r['up']) for r in results],round(time.time()-t,2),flush=True)
  D.append({'pairs':p,'tag':tag,'results':results})
json.dump(D,open('optimal15-first.json','w'),separators=(',',':'))
