"""Exact comparison-orbit reduction by permutation of isomorphic
connected components, with full automorphisms inside small components.
Large components use only certified twin permutations. This is a
measurement, not an independent mathematical proof certificate."""
from functools import lru_cache
from itertools import permutations,combinations
from collections import defaultdict,Counter
import gzip,json,sys,time,random
from projection_bound import below,bits,induced

@lru_cache(maxsize=100000)
def canon_maps(P):
 n=len(P)
 if n>6:
  # Identity, plus twin classes separately in orbit_key.
  return (P,(tuple(range(n)),))
 best=None;maps=[]
 for f in permutations(range(n)):
  R=[0]*n
  for i,row in enumerate(P):
   R[f[i]]=sum(1<<f[j] for j in bits(row))
  R=tuple(R)
  if best is None or R<best:best=R;maps=[f]
  elif R==best:maps.append(f)
 return best,tuple(maps)

def orbits(P):
 n=len(P);B=below(P);unseen=(1<<n)-1;comps=[];part={};local={};roles={}
 while unseen:
  root=unseen&-unseen;C=root;front=root
  while front:
   x=front.bit_length()-1;front^=1<<x
   new=(P[x]|B[x])&~C
   C|=new;front|=new
  unseen&=~C;vs=list(bits(C));Q=induced(P,C);can,maps=canon_maps(Q)
  ci=len(comps)
  # No assumption of isomorphism for large components beyond twins.
  qB=below(Q);tw=[min(j for j in range(len(Q)) if Q[i]==Q[j] and qB[i]==qB[j])for i in range(len(Q))]
  label=(can,ci if len(Q)>6 else -1)
  for i,x in enumerate(vs):
   part[x]=ci;local[x]=i;roles[x]=(label,min(f[tw[i]] for f in maps))
  comps.append((label,maps,tw))
 group=defaultdict(list)
 old=set()
 for x,y in combinations(range(n),2):
  if (P[x]|B[x])>>y&1:continue
  old.add(tuple(sorted(((P[x],B[x]),(P[y],B[y])))))
  a,b=part[x],part[y]
  if a!=b:key=(0,tuple(sorted((roles[x],roles[y]))))
  else:
   label,maps,tw=comps[a]
   i,j=local[x],local[y]
   key=(1,label,min(tuple(sorted((f[tw[i]],f[tw[j]]))) for f in maps))
  group[key].append((x,y))
 return len(old),len(group),group

if __name__=='__main__':
 with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
 A=[r for _,_,r in G['nodes'] if r['rule'][0]=='branch']
 if not A:A=[r for _,_,r in G['nodes'] if 'rejects'in r]
 rng=random.Random(16);N=min(int(sys.argv[2]) if len(sys.argv)>2 else 5000,len(A));stats=Counter();t=time.monotonic()
 for r in rng.sample(A,N):
  a,b,_=orbits(tuple(r['P']));assert b<=a
  stats['states']+=1;stats['twin reps']+=a;stats['component reps']+=b;stats['improved']+=a>b
 print(dict(stats),'seconds',round(time.monotonic()-t,2),canon_maps.cache_info(),flush=True)
