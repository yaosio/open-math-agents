"""Exact bit-parallel two-removal/three-addition projected ball constraints."""
from projected_ball_prune import *
def prune2(P,all_matches=False):
 P=set(P);out=sorted(set(range(243))-P);bb=[len(P&b) for b in B];nn=[len(P&n) for n in N]
 pairs=list(combinations(sorted(P),2));allmask=(1<<len(pairs))-1;vm={x:0 for x in P}
 for i,(a,b) in enumerate(pairs):vm[a]|=1<<i;vm[b]|=1<<i
 def threshold(S):
  union=both=0
  for v in S&P:
   z=vm[v];both|=union&z;union|=z
  return allmask,union,both,0,0
 BM=[threshold(b) for b in B];NM=[threshold(n) for n in N]
 BT=[[BM[c][min(3,max(0,bb[c]+a-9))] for a in range(4)] for c in range(243)]
 DT=[[NM[c][min(3,max(0,nn[c]+a-4))]|vm.get(c,0) for a in range(4)] for c in range(243)]
 assert all(bb[c]<=9 for c in range(243)) and all(nn[c]<=4 for c in P)
 # Precompute pair prefix condition; every later addition only shrinks deletion masks.
 S={};T={}
 for x,y in combinations(out,2):
  m=allmask
  for c in B[x]|B[y]:
   a=int(x in B[c])+int(y in B[c]);n=a-int(c in (x,y))
   m&=BT[c][a]
   if c in P or c in (x,y):m&=DT[c][n]
   if not m:break
  S[x,y]=m
 total=0;active=0;hist=Counter();best=[];t=time.monotonic()
 for x,y,z in combinations(out,3):
  m=S[x,y]&S[x,z]&S[y,z]
  if not m:continue
  # Only centers hit by all three can impose a condition not already tested in a pair.
  # If a newly added center is one of the triple, it already appeared in two pair tests;
  # its degree count can increase from two other additions, requiring the final check.
  for c in B[x]&B[y]&B[z]:
   n=3-int(c in (x,y,z));m&=BT[c][3]
   if c in P or c in (x,y,z):m&=DT[c][n]
   if not m:break
  if not m:continue
  active+=1;v=m.bit_count();total+=v;hist[v]+=1
  if all_matches or len(best)<100:best.append((x,y,z,m))
 return total,active,best,hist,time.monotonic()-t
if __name__=='__main__':
 import sys
 name=sys.argv[1];coords=tuple(map(int,sys.argv[2]))
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:W=[tuple(map(int,l)) for l in tar.extractfile(name+'.txt').read().decode().splitlines() if len(l)==7]
 P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};n,a,b,h,dt=prune2(P)
 import math,json
 print(name,coords,'raw',math.comb(99,2)*math.comb(144,3),'survivors',n,'active triples',a,'seconds',dt,flush=True)
 json.dump(dict(seed=name,coords=coords,total=n,active=a,sample=b),open(f'/tmp/a373-{name}-{sys.argv[2]}-prune2.json','w'))
