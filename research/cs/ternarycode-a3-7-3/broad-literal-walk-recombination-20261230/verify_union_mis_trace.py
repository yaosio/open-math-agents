"""Independent replay of all simple graph-reduction proof nodes.
The verifier reads literal ternary words, uses Python integer adjacency
bitsets, and checks every reduction/branch/clique-cover certificate.
It never runs the search algorithm or assumes the claimed bound."""
import sys,time,hashlib
from pathlib import Path
from collections import Counter
n,*W=map(int,Path(sys.argv[1]).read_text().split());assert len(W)==n==len(set(W))<=255 and min(W)>=0 and max(W)<2187
def hd(a,b):return sum((a//3**i)%3!=(b//3**i)%3 for i in range(7))
A=[sum(1<<j for j,b in enumerate(W) if i!=j and hd(a,b)<3) for i,a in enumerate(W)]
buf=Path(sys.argv[2]).read_bytes();p=0;stats=Counter();sys.setrecursionlimit(1000);t=time.monotonic()
def byte():
 global p
 assert p<len(buf),'trace ended early';z=buf[p];p+=1;return z
def vtx(alive):
 v=byte();assert v<n and alive>>v&1;return v
def go(A,alive,need):
 assert need>0,'unexpected success';c=chr(byte());stats[c]+=1
 if c=='C':
  assert alive.bit_count()<need
 elif c=='K':
  k=byte();assert k<need;seen=0
  for _ in range(k):
   m=byte();assert m>0;q=0
   for _ in range(m):
    v=vtx(alive);assert not(seen>>v&1) and not(q&~A[v]);q|=1<<v;seen|=1<<v
  assert seen==alive
 elif c=='I':
  v=vtx(alive);q=A[v]&alive;d=q.bit_count()
  if d==2:
   u=(q&-q).bit_length()-1;w=(q^(1<<u)).bit_length()-1;assert A[u]>>w&1
  else:assert d<=1
  go(A,alive&~(q|(1<<v)),need-1)
 elif c=='D':
  u=vtx(alive);v=vtx(alive);assert u!=v
  assert not (((A[u]&alive)|(1<<u)) & ~((A[v]&alive)|(1<<v)))
  go(A,alive&~(1<<v),need)
 elif c=='F':
  v=vtx(alive);u=vtx(alive);w=vtx(alive);assert len({u,v,w})==3
  assert (A[v]&alive)==((1<<u)|(1<<w)) and not(A[u]>>w&1)
  z=(A[u]|A[w])&alive&~((1<<u)|(1<<v)|(1<<w));L=alive&~((1<<u)|(1<<w));B=A.copy()
  q=L
  while q:
   b=q&-q;q-=b;j=b.bit_length()-1
   B[j]=(B[j]&~(1<<v))|(((z>>j)&1)<<v)
  B[v]=z;go(B,L,need-1)
 elif c=='B':
  v=vtx(alive);go(A,alive&~(A[v]|(1<<v)),need-1);go(A,alive&~(1<<v),need)
 else:raise AssertionError(('unknown or success opcode',c,p))
go(A,(1<<n)-1,int(sys.argv[3]));assert p==len(buf),'trailing trace'
print('VERIFIED UNSAT',n,'target',sys.argv[3],'nodes',sum(stats.values()),'ops',dict(stats),'bytes',len(buf),'sha256',hashlib.sha256(buf).hexdigest(),'seconds',round(time.monotonic()-t,3))
