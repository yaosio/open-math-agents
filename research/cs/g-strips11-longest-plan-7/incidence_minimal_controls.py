"""Independently test minimality constraints, exclusive witnesses,
3-move macros, and parity-deadline capacity on real BFS distances."""
import collections,random,itertools
random.seed(24051);n=7;N=128
def bfs(A,s,rev=False):
 d={s:0};q=collections.deque([s]);par={}
 while q:
  u=q.popleft()
  for i in range(n):
   v=u^(1<<i);src=v if rev else u;dst=u if rev else v;e=2*i+(dst>>i&1)
   if v in d or not any((src>>(p//2)&1)==p%2 for p in A[e]):continue
   d[v]=d[u]+1;par[v]=(u,e);q.append(v)
 return d,par
def copy(A):return [set(q)for q in A]
def minimize(A,s,g):
 A=copy(A);R=[(p,e)for e,q in enumerate(A)for p in q];random.shuffle(R)
 for p,e in R:
  A[e].remove(p)
  if g not in bfs(A,s)[0]:A[e].add(p)
 return A
def check(A,s,g):
 B=minimize(A,s,g);d,par=bfs(B,s);assert d[g]>=1
 term={2*i+(g>>i&1)for i in range(n)}
 actual=collections.Counter();ex=set();v=g
 while v!=s:
  u,e=par[v];actual[e]+=1;P=[p for p in B[e]if (u>>(p//2)&1)==p%2];assert P
  if len(P)==1:ex.add((P[0],e))
  v=u
 assert ex=={(p,e)for e,q in enumerate(B)for p in q}
 R=[set()for e in range(14)]
 for e,q in enumerate(B):
  assert actual[e]>=len(q)
  if q!={e^1}:
   for p in q:R[p].add(e)
 for p in range(14):
  for r in range(14):
   if p in R[r]:R[r]|=R[p]
 C=[]
 for e in range(14):
  t=len((R[e]|{e})&term);C.append(0 if not B[e] or not t else 51 if e in R[e] else t)
  assert actual[e]<=C[-1] or C[-1]==51
 for e in range(14):assert C[e]>=len(B[e^1])-int((e^1)in term)
 # Test the direct causal child budgets and the scalar peel.
 out=[set()for e in range(14)]
 for e,q in enumerate(B):
  if q!={e^1}:
   for p in q:out[p].add(e)
 for p in range(14):assert actual[p]<=int(p in term)+sum(actual[e]for e in out[p])
 U=set(range(14))
 while U:
  p=next((p for p in U if not out[p]&U),None)
  if p is None:break
  C[p]=min(C[p],int(p in term)+sum(C[e]for e in out[p]));C[p^1]=min(C[p^1],C[p]+int((p^1)in term));U-={p,p^1}
  assert actual[p]<=C[p] and actual[p^1]<=C[p^1]
 # Upper and lower graph bounds use any actual shortest path.
 lo=[{p for p in q if random.randrange(2)}for q in B]
 up=copy(A)
 D=d[g];Rup=bfs(up,g,True)[0];Rlo=bfs(lo,g,True)[0]
 Cset={g}
 for t in range(1,D+1):
  live={v for v in Rup if Rlo.get(v,999)>=t};parity=(g.bit_count()+t)%2
  need=D+1-t;assert sum(v.bit_count()%2==parity for v in live)>=(need+1)//2
  assert sum(v.bit_count()%2!=parity for v in live)>=need//2
  new=set()
  for u in Cset:
   for i in range(n):
    v=u^(1<<i);e=2*i+(u>>i&1)
    if v in live and any((v>>(p//2)&1)==p%2 for p in up[e]):new.add(v)
  Cset=new;assert Cset
 return D
def macro_test(A):
 count=0
 for e,row in enumerate(A):
  for p in row:
   other=row-{p};need=[u for u in range(128)if (u>>(e//2)&1)!=e%2 and (u>>(p//2)&1)==p%2 and not any((u>>(q//2)&1)==q%2 for q in other)]
   if not need:continue
   def enabled(a,e,u):return any((u>>(p//2)&1)==p%2 for p in a[e])
   B=copy(A);B[e]=other
   z=1<<(e//2)
   if all(any(enabled(A,2*i+((u>>i&1)^1),u) and enabled(B,e,u^(1<<i)) and enabled(A,2*i+(u>>i&1),u^(1<<i)^z) for i in range(7)if i!=e//2) for u in need):
    count+=1
    for u in need:assert u^z in bfs(B,u)[0]
 return count
mx=0;cases=0;macros=0
for t in range(700):
 A=[set()for e in range(14)]
 for e in range(14):
  if random.randrange(20)==0:A[e]={e^1};continue
  for j in range(n):
   if j!=e//2 and random.randrange(4)==0:A[e].add(2*j+random.randrange(2))
 s=random.randrange(128);D=bfs(A,s)[0]
 if len(D)>1:
  g=max(D,key=D.get);mx=max(mx,check(A,s,g));cases+=1
 if t<100:macros+=macro_test(A)
print('PASS',cases,'minimal goal/path controls, max length',mx,macros,'three-flip redundancy controls')
