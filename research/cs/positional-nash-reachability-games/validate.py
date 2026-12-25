from synth import Synth,equilibrium
import random,itertools,time
R=random.Random(292)
def valid_instance(n,k):
 while 1:
  G=[sorted([R.randrange(n),R.randrange(n)])for _ in range(n)]
  if not all(any(w in G[v]for v in range(w))for w in range(1,n)):continue
  own=[0];used=1
  for v in range(1,n):
   p=R.randrange(min(used+1,k));own.append(p);used=max(used,p+1)
  if used!=k:continue
  t=[[R.randrange(1<<k),R.randrange(1<<k)]for _ in range(n)]
  if any(not any(t[v][e]>>p&1 for v in range(n)for e in range(2))for p in range(k)):continue
  return G,own,t
def brute_ne(G,owner,T,z,k):
 # Independent: each unilateral positional response enumerated; reaches
 # same objective as any history-dependent response because reachability.
 def wins(s):
  vis=set();v=0;mask=0
  while v not in vis:
   vis.add(v);e=s>>v&1;mask|=T[v][e];v=G[v][e]
  return mask
 original=wins(z)
 for p in range(k):
  if original>>p&1:continue
  owned=sum(1<<v for v in range(len(G))if owner[v]==p)
  for alt in range(1<<len(G)):
   if (alt^z)&~owned:continue
   if wins(alt)>>p&1:return False
 return True
checks=0;start=time.monotonic()
for n,k in [(3,3),(4,3),(5,3),(6,3),(6,4)]:
 for _ in range(200):
  G,own,T=valid_instance(n,k);z=R.randrange(1<<n)
  a=equilibrium(G,own,T,z,k);b=brute_ne(G,own,T,z,k)
  assert a==b
  S=Synth(n,k,True,fixed=(G,own,T));S.profile(z)
  c=S.s.solve();assert c== (not a),(n,k,G,own,T,z,a,c)
  S.s.delete();checks+=1
print('Exact SAT profile encoding vs independent deviation enumeration:',checks,'fixed arena/profile cases passed',time.monotonic()-start)
