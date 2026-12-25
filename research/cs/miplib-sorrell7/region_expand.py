"""Exact union relaxation: add all outsiders whose core blockers lie in a selected region."""
import sys,itertools,functools,collections,time
from pathlib import Path
src=sys.argv[1]; out=sys.argv[2]; K=int(sys.argv[3]) if len(sys.argv)>3 else 0
a=list(map(int,Path(src).read_text().split()));n,t=a[:2];F=set(a[2:2+n]);V=set(F);p=2+n
for _ in range(t):
 l,r,m=a[p:p+3];p+=3;V.update(a[p:p+l]);p+=l+m
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
X=[(w,frozenset(f for f in F if bad(w,f)))for w in range(2048)if w not in V]
# Zero-core first. For positive K, select region exactly from command-line integers.
U=set(map(int,sys.argv[4:]))
assert len(U)==K and U<=F
added={w for w,s in X if s<=U}
V|=added
print('add',len(added),'region',U,'union',len(V),flush=True)
def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
rem=set(V);Fi=[];B=[]
while rem:
 q=[min(rem)];rem.remove(q[0])
 for x in q:
  hits={y for y in rem if bad(x,y)};q.extend(sorted(hits));rem-=hits
 if len(q)==1:Fi+=q
 else:B.append(sorted(q))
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
 start=time.monotonic();r,z=mis((1<<len(W))-1)
 print('block',len(W),'alpha',r,'MIS memo',mis.cache_info().currsize,'seconds',time.monotonic()-start,flush=True)
 return r,z
alpha=len(Fi);records=[];answer=list(Fi)
for W in B:
 r,z=optimum(W);alpha+=r;records.append((W,r));answer.extend(W[i]for i in ids(z))
print('union',len(V),'alpha',alpha,flush=True)
if alpha>=199:
 assert all(not bad(x,y)for x,y in itertools.combinations(answer,2))
 Path('answer-region.txt').write_text(''.join(f'{x:011b}\n' for x in sorted(answer)))
with open(out,'w')as f:
 print(len(Fi),len(B),file=f);print(*sorted(Fi),file=f)
 for W,r in records:print(len(W),r,0,file=f);print(*W,file=f)
