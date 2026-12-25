"""Advance gadget union using a checked code, preserve independent-component tables."""
import sys,itertools
from pathlib import Path
src,ans,out=sys.argv[1:]
a=list(map(int,Path(src).read_text().split()));n,t=a[:2];V=set(a[2:2+n]);p=2+n
for _ in range(t):
 l,r,m=a[p:p+3];p+=3;V.update(a[p:p+l]);p+=l+m
Z={int(w,2)for w in Path(ans).read_text().split()}
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
assert len(Z)>=198 and all(not bad(x,y) for x,y in itertools.combinations(Z,2))
assert Z-V
V|=Z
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
 assert len(W)<=64,('component too large',len(W))
 U=(1<<len(W))-1;A=[sum(1<<j for j,w in enumerate(W) if i!=j and not bad(v,w)) for i,v in enumerate(W)]
 sol=[]
 def bk(R,P,X):
  if len(sol)>2000000:raise RuntimeError('maximal-set cap')
  if not(P|X):sol.append(R);return
  u=max(ids(P|X),key=lambda v:(P&A[v]).bit_count())
  for v in ids(P&~A[u]):
   b=1<<v;bk(R|b,P&A[v],X&A[v]);P^=b;X|=b
 bk(0,U,0)
 return sorted(sol,key=int.bit_count,reverse=True)
alpha=len(F);count=1;records=[];answer=list(F)
for W in B:
 L=maximal(W);r=L[0].bit_count();alpha+=r;count*=sum(m.bit_count()==r for m in L)
 print('block',len(W),'alpha',r,'maximal sets',len(L),'maximum sets',sum(m.bit_count()==r for m in L),flush=True)
 records.append((W,r,L));answer.extend(W[i] for i in ids(L[0]))
print('union',len(V),'alpha',alpha,'max codes',count,flush=True)
if alpha>=199:
 assert all(not bad(x,y) for x,y in itertools.combinations(answer,2))
 Path('answer-union.txt').write_text(''.join(f'{x:011b}\n' for x in sorted(answer)))
 raise SystemExit(0)
with open(out,'w')as f:
 print(len(F),len(B),file=f);print(*sorted(F),file=f)
 for W,r,L in records:print(len(W),r,len(L),file=f);print(*W,file=f);print(*L,file=f)
