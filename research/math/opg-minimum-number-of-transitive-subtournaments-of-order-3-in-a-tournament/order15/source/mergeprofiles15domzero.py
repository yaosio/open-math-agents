import json,itertools as I
from pathlib import Path
from profile15branches import profile_permute,parity
P=list(I.permutations(range(3)));al=[(a,b,7^(a|b)) for a in range(8) for b in range(8) if not a&b]
def transforms(t,scyc,ncyc):
 r=set()
 for g in P:
  for rev in (0,1):
   if ncyc and rev!=parity(g):continue
   for s in P:
    if scyc:
     if parity(s)!=rev:continue
    elif s!=((2,1,0) if rev else (0,1,2)):continue
    r.add(tuple(profile_permute(t[g[i]],s) for i in range(3)))
 return r
def capacity(t):return max(sum(t[i][a[i]] for i in range(3)) for a in al)
def mx(t,u):return tuple(tuple(max(x,y) for x,y in zip(a,b)) for a,b in zip(t,u))
def covers(t,u):return all(x<=y for a,b in zip(t,u) for x,y in zip(a,b))
def merge(bank,scyc,ncyc):
 need=14+ncyc;reps={tuple(map(tuple,p)) for p in bank};orig=reps.copy()
 def orb(t):return transforms(t,scyc,ncyc)
 def canon(t):return min(orb(t))
 while True:
  candidates=[]
  for t,u in I.combinations(sorted(reps),2):
   for v in orb(u):
    q=mx(t,v)
    if capacity(q)<need:
     q=canon(q)
     rm={w for w in reps if any(covers(z,q) for z in orb(w))}
     # Greedy maximize count removed, then favor broader upper bound.
     candidates.append((-len(rm),-sum(sum(x) for x in q),q,tuple(sorted(rm))))
  if not candidates:break
  _,_,q,rm=min(candidates);reps.difference_update(rm);reps.add(q)
 assert all(any(any(covers(v,w) for v in orb(t)) for w in reps) for t in orig)
 print(scyc,ncyc,len(orig),'->',len(reps))
 return sorted(reps)
if __name__=='__main__':
 d=json.load(open('tt3/results/15-domzero-profiles.json'));out={}
 for k,b in d.items():out[k]=merge(b,int(k[0]),int(k[1]))
 Path('tt3/results/15-domzero-merged-profiles.json').write_text(json.dumps(out,separators=(',',':')))
