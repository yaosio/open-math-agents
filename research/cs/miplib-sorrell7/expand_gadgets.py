"""Build connected components of incumbent union; enumerate all maximal sets."""
import collections,itertools
from pathlib import Path
a=list(map(int,Path('cube-data.txt').read_text().split()));n,t=a[:2];V=set(a[2:2+n]);i=2+n
for j in range(t):
 r=a[i];i+=1;V.update(a[i:i+2*r]);i+=2*r
Z={int(w,2)for w in Path('neutral-cube-outside.txt').read_text().split()}
V|=Z
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
assert len(Z)==198 and all(not bad(x,y) for x,y in itertools.combinations(Z,2))
rem=set(V);F=[];B=[]
while rem:
 q=[min(rem)];rem.remove(q[0])
 for x in q:
  hits={y for y in rem if bad(x,y)};q.extend(sorted(hits));rem-=hits
 if len(q)==1:F+=q
 else:B.append(sorted(q))
def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
def maximal(W):
 U=(1<<len(W))-1;A=[sum(1<<j for j,w in enumerate(W) if i!=j and not bad(v,w)) for i,v in enumerate(W)]
 sol=[]
 def bk(R,P,X):
  if not(P|X):sol.append(R);return
  u=max(ids(P|X),key=lambda v:(P&A[v]).bit_count())
  for v in ids(P&~A[u]):
   b=1<<v;bk(R|b,P&A[v],X&A[v]);P^=b;X|=b
 bk(0,U,0)
 return sorted(sol,key=int.bit_count,reverse=True)
with open('gadget-data.txt','w')as f:
 print(len(F),len(B),file=f);print(*sorted(F),file=f)
 alpha=len(F);count=1
 for W in B:
  L=maximal(W);r=L[0].bit_count();alpha+=r;count*=sum(m.bit_count()==r for m in L)
  print('block',len(W),'alpha',r,'maximal sets',len(L),'maximum sets',sum(m.bit_count()==r for m in L))
  print(len(W),r,len(L),file=f);print(*W,file=f);print(*L,file=f)
 print('union',len(V),'alpha',alpha,'max codes',count)
