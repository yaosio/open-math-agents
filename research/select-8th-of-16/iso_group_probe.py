"""Check whether the latest grouped graph still contains exact isomorphic
claims not captured by the capped global-dominance scan."""
import sys,collections,json,gzip,time,os
os.environ['SELECTION_NORMAL_CACHE']='1'
from disk_oracle import normalize,degree_key
from projection_bound import below,bits
from chronological_dominance import inclusion
s=open('verify_unconditional_root.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
B=collections.defaultdict(list);seen=0;dups=0;checks=0;same=0;t=time.monotonic()
for mode,obj in stream_items(sys.argv[1]):
 if mode!='node':continue
 sid,i,R=obj;P,k=normalize(tuple(R['P']),R['k']);v=R['b']+1;key=degree_key(P,k)
 if k==len(P)+1-k:key=min(key,degree_key(below(P),k))
 bucket=B[key];found=False
 for j,(Q,w,rr) in enumerate(bucket):
  if P==Q:f=list(range(len(P)));same+=1
  else:
   checks+=1;f=inclusion(P,Q)
   if f is None and k==len(P)+1-k:checks+=1;f=inclusion(below(P),Q)
  if f is not None:
   dups+=1;found=True
   if v>w:bucket[j]=(P,v,(sid,i))
   break
 if not found:bucket.append((P,v,(sid,i)))
 seen+=1
 if seen%20000==0:print(seen,'dups',dups,'exact',same,'checks',checks,'sec',time.monotonic()-t,flush=True)
print('FINAL',seen,'dups',dups,'exact',same,'buckets',len(B),'checks',checks,'max bucket',max(map(len,B.values())),'sec',time.monotonic()-t,flush=True)
