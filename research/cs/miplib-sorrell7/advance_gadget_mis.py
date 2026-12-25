"""Extend by a verified neutral code, solve each component via memoized MIS."""
import sys,itertools,functools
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
def optimum(W):
 A=[sum(1<<j for j,w in enumerate(W) if i!=j and bad(v,w))for i,v in enumerate(W)]
 @functools.lru_cache(None)
 def mis(m):
  if not m:return 0,0
  if mis.cache_info().currsize>3000000:raise RuntimeError('MIS cap')
  v=-1;d=-1
  for u in ids(m):
   k=(A[u]&m).bit_count()
   if k<=1:
    r,z=mis(m&~(A[u]|1<<u));return r+1,z|1<<u
   if k>d:v,d=u,k
  part=m&-m;seen=0
  while part!=seen:
   delta=part&~seen;seen=part
   for u in ids(delta):part|=A[u]&m
  if part!=m:
   a,x=mis(part);b,y=mis(m&~part);return a+b,x|y
  a,x=mis(m&~(1<<v));b,y=mis(m&~(A[v]|1<<v))
  return (a,x) if a>=b+1 else (b+1,y|1<<v)
 r,z=mis((1<<len(W))-1)
 print('block',len(W),'alpha',r,'MIS memo',mis.cache_info().currsize,flush=True)
 return r,z
alpha=len(F);records=[];answer=list(F)
for W in B:
 r,z=optimum(W);alpha+=r;records.append((W,r));answer.extend(W[i]for i in ids(z))
print('union',len(V),'alpha',alpha,flush=True)
if alpha>=199:
 assert all(not bad(x,y) for x,y in itertools.combinations(answer,2))
 Path('answer-union.txt').write_text(''.join(f'{x:011b}\n' for x in sorted(answer)))
 raise SystemExit(0)
assert max(map(len,B))<=64, 'current C++ mask limit'
with open(out,'w')as f:
 print(len(F),len(B),file=f);print(*sorted(F),file=f)
 for W,r in records:print(len(W),r,0,file=f);print(*W,file=f)
