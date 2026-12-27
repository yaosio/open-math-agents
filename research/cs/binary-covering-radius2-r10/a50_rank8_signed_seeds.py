import itertools,json,collections,time
from agent_signed_fourplanes_r8_cover import readcases, cover, dif
from agent_signed_fourplanes_r7_cover import can
N=256;MASK=(1<<N)-1
def masks(B):
 bs=set(B);planes=set()
 for a in B:
  for b,c in itertools.combinations(bs-{a},2):
   d=a^b^c
   if d in bs and len({a,b,c,d})==4:planes.add(tuple(sorted((a,b,c,d))))
 P=sorted(planes);by={x:[p for p in P if x in p]for x in B}
 def rec(R,L):
  if not R:yield L;return
  x=min(R)
  for p in by[x]:
   if set(p)<=R:yield from rec(R-set(p),L+[p])
 yield from rec(bs,[])
def forced(B,planes):
 bs=set(B)
 for choice in itertools.product(range(3),repeat=4):
  F=set();diag=set()
  for P,k in zip(planes,choice):
   ds=[P[0]^P[i] for i in range(1,4)];diag.add(ds[k]);F.update(ds[j]for j in range(3)if j!=k)
  if F&diag:continue
  if any(a^b in F for i,P in enumerate(planes)for Q in planes[:i]for a in P for b in Q):continue
  ct=collections.Counter(a^b for a in F for b in B)
  if any(ct[x]!=2 for x in bs) or any(v>1 for x,v in ct.items()if x not in bs):continue
  yield tuple(sorted(F))
allB=set(tuple(sorted(B))for B,_,_ in readcases('agent-signed-fourplanes-r8.txt'))

with open('a50-rank8-signed-seeds.in','w')as f:
 for i,B in enumerate(sorted(allB)):
  Fs=set()
  for pl in masks(B):Fs.update(forced(B,pl))
  print(i,len(Fs),file=f);print(*B,file=f)
  for F in sorted(Fs):print(len(F),*F,file=f)
