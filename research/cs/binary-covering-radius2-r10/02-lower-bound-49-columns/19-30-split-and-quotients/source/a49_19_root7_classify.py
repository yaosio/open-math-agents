"""GL5 orbit BFS via normalized basis exchange and adjacent swaps."""
import collections,re,json,time
P={}
for l in open('a49-19-root7-marked.log'):
 a,c=l[5:].strip().split(' cent ');a=tuple(sorted(map(int,a.strip(',').split(','))));c=int(c)
 P[a]=c
print('normalized unmarked',len(P),'marked',sum(c.bit_count()for c in P.values()),flush=True)
V=set((a,c)for a,m in P.items()for c in range(32)if m>>c&1)
R=[];E=[1,2,4,8,16]
def exchange(a,c):
 for i in range(4):
  def f(x):return x^(((x>>i^x>>(i+1))&1)*(3<<i))
  yield tuple(sorted(f(x)for x in a)),f(c)
 for v in a:
  if v in E:continue
  for i in range(5):
   if not(v>>i&1):continue
   # involution maps v to e_i, fixing other basis vectors.
   d=v^(1<<i)
   def f(x):return x^(d if x>>i&1 else 0)
   yield tuple(sorted(f(x)for x in a)),f(c)
while V:
 z=min(V);V.remove(z);Q=[z]
 for a,c in Q:
  for x in exchange(a,c):
   assert x[0]in P and P[x[0]]>>x[1]&1
   if x in V:V.remove(x);Q.append(x)
 R.append(z)
 print('orbit',len(R)-1,'size',len(Q),'rep',z,flush=True)
json.dump(R,open('a49-19-root7-marked-orbits.json','w'))
print('total',len(R))
