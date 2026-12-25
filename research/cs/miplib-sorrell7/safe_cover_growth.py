"""Expand an exact region by capacitated clique groups despite cross edges."""
import sys,itertools,collections,random,time,json
from pathlib import Path
src=sys.argv[1];out=sys.argv[2];a=list(map(int,Path(src).read_text().split()));n,t=a[:2];F=a[2:2+n];V=set(F);p=2+n;blocks=[]
for _ in range(t):
 l,r,m=a[p:p+3];p+=3;W=a[p:p+l];p+=l+m;V.update(W);blocks.append((W,r))
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
def maximal(L):
 A=[sum(1<<j for j,w in enumerate(L)if i!=j and bad(v,w))for i,v in enumerate(L)]
 def ids(m):
  while m:
   b=m&-m;yield b.bit_length()-1;m-=b
 ans=[]
 def bk(R,P,X):
  if not(P|X):ans.append(frozenset(L[i]for i in ids(R)));return
  u=max(ids(P|X),key=lambda v:(P&A[v]).bit_count())
  for v in ids(P&~A[u]):
   b=1<<v;bk(R|b,P&A[v],X&A[v]);P^=b;X|=b
 bk(0,(1<<len(L))-1,0);return ans
P=[maximal([w for w in range(2048)if w not in V and bad(f,w)])for f in F]
print('groups',len(F),'clique choices',sum(map(len,P)),flush=True)
rng=random.Random(4988);best=set();bestchoices=None;start=time.monotonic()
for trial in range(200):
 counts=collections.Counter();choices=[None]*len(F);order=list(range(len(F)))
 rng.shuffle(order)
 for i in order:
  q=max(P[i],key=lambda q:(sum(not counts[x]for x in q),rng.random()))
  choices[i]=q;counts.update(q)
 for _ in range(8):
  changes=0;rng.shuffle(order)
  for i in order:
   old=choices[i];counts.subtract(old)
   q=max(P[i],key=lambda q:(sum(not counts[x]for x in q),q==old,rng.random()))
   choices[i]=q;counts.update(q);changes+=q!=old
  if not changes:break
 new=set(x for x,c in counts.items()if c)
 if len(new)>len(best):best,bestchoices=new,choices[:];print('best added',len(best),'trial',trial,'seconds',time.monotonic()-start,flush=True)
# Each new vertex occurs in exactly one block after deterministic assignment.
seen=set();groups=[]
for f,Q in zip(F,bestchoices):
 A=[f]+sorted(Q-seen);seen.update(Q)
 assert all(bad(x,y)for x,y in itertools.combinations(A,2));groups.append(A)
assert seen==best and not seen&V
Z={int(x,2)for x in (Path(__file__).resolve().parent/'baseline-198.txt').read_text().split()}
assert len(Z)==198 and Z<=V and all(not bad(x,y)for x,y in itertools.combinations(Z,2))
assert sum(r for _,r in blocks)+len(groups)==198
Path(out).write_text(json.dumps({'old_blocks':[{'words':W,'alpha':r}for W,r in blocks],'clique_groups':groups,'union_size':len(V|best),'old_union':len(V),'added':len(best)},indent=2))
print('SAFE exact union',len(V|best),'alpha 198, additional',len(best),flush=True)
