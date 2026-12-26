from rich_entry import *
from symbolic_pump_multi import audit
from random import Random
from time import monotonic
from itertools import groupby
def candidate(w,bad):
 if rich(w):return w
 b=w[0];C=Counter(w)
 lack=[a for a in (0,1,2)for _ in range(max(0,2-C[a]))]
 if len(lack)>1:return None
 targets=lack or list(range(5))
 for i,x in enumerate(w[1:],1):
  for y in targets:
   if x==y or y==b or (x in (0,1,2)and C[x]<=2):continue
   u=w[:i]+(y,)+w[i+1:]
   if rich(u)and word_source(u)is not None and key(u)not in bad:return u
 return None
def compressed_path(W):
 # Keep two letters of each common unchanged neutral run; put its
 # entire arbitrary additional length at a fixed unchanged position.
 L=len(W[0]);rows=[[]for w in W];pumps=[];j=0;ix=0
 while j<L:
  if all(w[j]==1 for w in W):
   k=j
   while k<L and all(w[k]==1 for w in W):k+=1
   c=k-j
   if c>=3:
    for R in rows:R.extend([1,1])
    pumps.append(ix);ix+=2
   else:
    for R in rows:R.extend([1]*c)
    ix+=c
   j=k
  else:
   for R,w in zip(rows,W):R.append(w[j])
   ix+=1;j+=1
 d=len(pumps)
 return [tuple((a,1,tuple(int(i==p)for p in pumps))for i,a in enumerate(R))for R in rows]
def solve(n,pa,pb,tries=500):
 bad,RK,exc,R=go(n,pa,pb);rng=Random(472);sample=rng.sample(sorted(R),min(tries*6,len(R)));C=Counter();time0=monotonic();out=[]
 for w in sample:
  if rich(w):continue
  u=candidate(w,bad)
  if u is None:continue
  S=compressed_path([w,u]);d=len(S[0][0][2])
  if not d:continue
  if not rich(tuple(a for a,b,c in S[1])):C['base not rich']+=1;continue
  tests=[audit(s)for s in S]
  C['certified' if all(a for a,b in tests)else 'unsafe family']+=1;C[f'd={d}']+=1
  if all(a for a,b in tests):out.append(S)
  if C['certified']+C['unsafe family']>=tries:break
 print(n,'symbolic neutral-pump families',C,'unique certificates',len(set(tuple(map(tuple,S))for S in out)),'seconds',round(monotonic()-time0,3),flush=True)
 json.dump(out,open(f'pump-rich-families-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
