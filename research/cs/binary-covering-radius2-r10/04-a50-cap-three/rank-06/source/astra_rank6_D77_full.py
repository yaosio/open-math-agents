from astra_rank6_D77_radical_lp import *
import os,sys,time
spec=[(77,)+t for t in odd(-1,6,77,True)]
name='astra-rank6-D77-radical-full.jsonl'
seen=set()
if os.path.exists(name):
 for line in open(name):
  t,a,b,c,y=json.loads(line);seen.add((tuple(t),a,b,c))
total=bad=0;start=time.monotonic()
with open(name,'a',buffering=1)as f:
 for line in open('astra-rank6-D77-Aquotient.out'):
  a,b,c,_,*n=map(int,line.split());Y=[25]+[-7 if a>>(j-1)&1 else 5 if b>>(j-1)&1 else -3 if c>>(j-1)&1 else 1 for j in range(1,16)]
  for t in spec:
   D,R,m,_,_,_,k,_=t
   if abs(m)>n[0]or m%2!=n[0]%2 or k<a.bit_count()or (t,a,b,c)in seen:continue
   q=make(t,Y,n)
   if q is None:continue
   E,b0=q;y=cert_group(E,b0,16)if E.size else (None,-1)
   f.write(json.dumps([t,a,b,c,y[0]if y else None])+'\n');total+=1;bad+=bool(y)
   if total%100==0:print('checked',total,'excluded',bad,'elapsed',round(time.monotonic()-start,2),flush=True)
print('complete',total,bad,flush=True)
