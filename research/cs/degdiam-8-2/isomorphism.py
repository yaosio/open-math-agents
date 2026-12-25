"""Exact simultaneous equitable color refinement and individualization."""
import sys,time,json,collections
from pathlib import Path
def read(f):
 a=list(map(int,Path(f).read_text().split()));G=[set()for _ in range(a[0])]
 for u,v in zip(a[2::2],a[3::2]):G[u].add(v);G[v].add(u)
 return G
A=read(sys.argv[1]);B=read(sys.argv[2]);n=len(A);assert len(B)==n
calls=0
def initial(G):
 return [tuple(sorted((int(v in G[u]),len(G[u]&G[v]))for v in range(n)if u!=v))for u in range(n)]
def recolor(a,b):
 D={x:i for i,x in enumerate(sorted(set(a+b)))};return [D[x]for x in a],[D[x]for x in b]
def search(a,b):
 global calls
 calls+=1
 while 1:
  if collections.Counter(a)!=collections.Counter(b):return
  c,d=recolor([(a[u],tuple(sorted(a[v]for v in A[u])))for u in range(n)],[(b[u],tuple(sorted(b[v]for v in B[u])))for u in range(n)])
  if len(set(a))==len(set(c)):a,b=c,d;break
  a,b=c,d
 if collections.Counter(a)!=collections.Counter(b):return
 C=collections.defaultdict(list);D=collections.defaultdict(list)
 for i in range(n):C[a[i]].append(i);D[b[i]].append(i)
 L=[(len(v),k)for k,v in C.items()if len(v)>1]
 if not L:
  M=[D[a[i]][0]for i in range(n)];assert len(set(M))==n
  if all({M[v]for v in A[u]}==B[M[u]]for u in range(n)):return M
  return
 k=min(L)[1];u=C[k][0];z=max(a)+1
 for v in D[k]:
  aa=a[:];bb=b[:];aa[u]=bb[v]=z
  M=search(aa,bb)
  if M is not None:return M
st=time.monotonic();M=search(*recolor(initial(A),initial(B)))
print('isomorphic',M is not None,'nodes',calls,'seconds',time.monotonic()-st)
if M is not None:Path('near-graph-isomorphism.json').write_text(json.dumps(M))
