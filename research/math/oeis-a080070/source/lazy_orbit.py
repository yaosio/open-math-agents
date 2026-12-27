"""Lazy exact frontier evaluator for T_{n+1}=L+M(T_n).
M(A+[B])=[M(A)]+M(B). Avoid expanding transformed forests away from their final roots.
Expression size proves emptiness; each split is memoized. No approximation.
"""
import sys,time
sys.setrecursionlimit(1000000)
E=0; nodes=[('E',0,0)];sizes=[0];ids={}
def intern(op,a,b,s):
 k=(op,a,b);v=ids.get(k)
 if v is None:v=len(nodes);ids[k]=v;nodes.append(k);sizes.append(s)
 return v
def snoc(a,b):return intern('N',a,b,sizes[a]+sizes[b]+1)
L=snoc(E,E)
def add(a,b):
 if not a:return b
 if not b:return a
 return intern('C',a,b,sizes[a]+sizes[b])
def M(a):
 if sizes[a]<=1:return a
 return intern('M',a,0,sizes[a])
memo={L:(E,E)}
def last(x):
 q=memo.get(x)
 if q is not None:return q
 assert x
 op,a,b=nodes[x]
 if op=='N':q=(a,b)
 elif op=='C':
  p,ch=last(b)
  q=(add(a,p),ch)
 else:
  assert op=='M'
  p,ch=last(a)
  first=snoc(E,M(p))
  if not ch:q=(E,M(p))
  else:
   z,y=last(M(ch))
   q=(add(first,z),y)
 assert sizes[q[0]]+sizes[q[1]]+1==sizes[x]
 memo[x]=q
 return q

def marks(n):
 t=E
 for i in range(1,n+1):
  t=add(L,M(t))
  p,ch=last(t)
  assert sizes[t]==i
  yield i,ch==E

if __name__=='__main__':
 N=int(sys.argv[1]);m=0;start=time.perf_counter();h=0;worst=10**9
 for n,hit in marks(N):
  if hit:m+=1;h=(h*1000003+n)&((1<<64)-1)
  if n>=18:worst=min(worst,n-3*m)
  if n%1000==0 or n==N:print(n,m,'slack',n-3*m,'worst',worst,'hash',h,'expr',len(nodes),'split',len(memo),'seconds',time.perf_counter()-start,flush=True)
