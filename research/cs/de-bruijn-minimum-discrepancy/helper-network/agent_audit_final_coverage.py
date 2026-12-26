from final_collision_repair import *
from collision_source_symbolic import sources
from near_symbolic_bases import canonseg
from itertools import chain
from collections import Counter
from time import monotonic
def run(n):
 t=monotonic();P,C,J=seed(n);B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    T=cv(T)
    if tuple(z)!=(1,)*5:I[signature(T)[0]].append(T)
 @lru_cache(None)
 def blocked(S):return might_core(S)or may_collide(S,PROMO)or any(may_collide(S,T)for T in I[signature(S)[0]])
 for q in json.load(open('collision-source-exception-residue-private-attached.json')):
  if not blocked(cv(q[2])):J.add(cv(q[0]))
 for s,h in json.load(open('collision-source-exception-residue-attached.json')):
  if not blocked(cv(h)):J.add(cv(s))
 for kind,tag,p,hit in json.load(open(f'final-candidates-verified-{n}.json')):
  J.add(cv(p[0]))
 @lru_cache(maxsize=250000)
 def covered(S):return active_core(S,n)or J.find(S) is not None
 def tail_split(S):
  if signature(S)[0]!=(1,4,4)or not any(S[-1][2]):return [S]
  j=next(i for i,x in enumerate(S[-1][2])if x)
  return [tuple((a,l,P[:j]+P[j+1:])for a,l,P in S),tuple((a,l+P[j],P)for a,l,P in S)]
 for kind in ('collision-source','nohead'):
  S=list(map(cv,json.load(open(f'{kind}-symbolic-bases.json'))));K=Counter();U=[]
  for j,s in enumerate(S):
   if covered(s):K['whole']+=1;continue
   miss=[]
   for V in cover(s):
    if covered(V):K['cone']+=1;continue
    for W in cover(V):
     if covered(W):K['subcone']+=1;continue
     for R in residue_split(W):
      if covered(R):K['residue']+=1;continue
      for X in split_short_runs(R):
       if covered(X):K['short']+=1;continue
       for Y in split_low(X):
        if covered(Y):K['low']+=1;continue
        for Z in tail_split(Y) if kind=='nohead' else [Y]:
         if covered(Z):K['tail']+=1;continue
         miss.append(Z)
   if miss:U.extend(miss);K['unresolved original']+=1
   else:K['covered partition']+=1
  print(n,kind,len(S),K,'unresolved',len(set(U)),'sec',monotonic()-t,flush=True)
  json.dump(sorted(set(U)),open(f'agent-mixed-coverage-unresolved-{kind}-{n}.json','w'))
# Direct exact enumeration of source family generator output, not finite sampled words.
Q0=json.load(open('collision-symbolic-bases.json'));H={canonseg([(a,l,tuple(P))for a,l,P in S])for pair in Q0 for S in pair}
Q=set(chain.from_iterable(sources(S)for S in H));D=set(map(cv,json.load(open('collision-source-symbolic-bases.json'))))
assert Q==D,(len(Q-D),len(D-Q))
print('regenerated collision source catalogue',len(H),'helper families =>',len(Q),'forced source families',flush=True)
for n in (7,5):run(n)
