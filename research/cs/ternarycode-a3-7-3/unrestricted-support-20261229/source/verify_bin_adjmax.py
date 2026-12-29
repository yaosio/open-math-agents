"""Independent normalized-code orbit BFS and threshold clique refutations."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
def dist(a,b):return (a^b).bit_count()
def catalog(n,k):
 # independent include/exclude via adjacency integer mask.
 nbr=[sum(1<<j for j in range(1<<n) if dist(i,j)>=3) for i in range(1<<n)]
 out=set()
 def rec(chosen,mask):
  if len(chosen)==k:out.add(tuple(chosen));return
  while mask.bit_count()>=k-len(chosen):
   b=mask&-mask;i=b.bit_length()-1;mask^=b
   rec(chosen+[i],mask&nbr[i])
 rec([0],nbr[0]);return out
def reps(n,k,a):
 seen=set();cat=catalog(n,k);out=[]
 swaps=[i for i in range(n-1) if i!=a-1]
 def perm(w,i):return w if ((w>>i)^(w>>(i+1)))&1==0 else w^(3<<i)
 for c in sorted(cat):
  if c in seen:continue
  z={c};todo=[c]
  while todo:
   x=todo.pop()
   opts=[tuple(sorted(perm(w,i) for w in x)) for i in swaps]
   opts+=[tuple(sorted(w^u for w in x)) for u in x]
   for y in opts:
    if y not in z:z.add(y);todo.append(y)
  assert z<=cat;seen.update(z);out.append(c)
 assert seen==cat
 return out,len(cat)
def no_clique(P,k):
 # independent threshold search, branch on minimum-degree vertex with degree filter
 if k<=0:return False
 if len(P)<k:return True
 while True:
  p=[x for x in P if sum(dist(x,y)>=3 for y in P)>=k-1]
  if len(p)<k:return True
  if len(p)==len(P):break
  P=p
 x=min(P,key=lambda x:sum(dist(x,y)>=3 for y in P))
 rest=[y for y in P if y!=x]
 return no_clique([y for y in rest if dist(x,y)>=3],k-1) and no_clique(rest,k)
checks=[(5,3,6,5,5),(5,4,6,5,4)]
for k,face,supra in [(5,3,11),(6,2,10),(7,1,9),(8,0,8)]:
 checks.extend([(6,k,5,5,face),(6,k,7,6,supra),(6,k,4,4,2)])
for n,k,v,a,cap in checks:
 R,N=reps(n,k,a);mask=(1<<a)-1;need=3-(n+v-2*a)
 for C in R:
  P=[x for x in range(1<<v) if all(dist(x&mask,w&mask)>=need for w in C)]
  assert no_clique(P,cap+1),(n,k,v,a,cap,C)
 print(n,k,'->',v,a,'cap',cap,'independent',N,'normalized ->',len(R),'reps',flush=True)
