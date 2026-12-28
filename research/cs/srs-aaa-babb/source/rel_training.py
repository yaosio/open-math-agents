"""Generate exact small-width *positive training obligations* for regular
relation overapproximation. Never use this to infer unbounded termination."""
import sys,json,collections
from rel_cegis import rank
def reach0(G):
 n=len(G);d=[0]*n
 for es in G:
  for v in es[0]:d[v]+=1
 Q=collections.deque(i for i,x in enumerate(d) if x==0);O=[]
 while Q:
  u=Q.popleft();O.append(u)
  for v in G[u][0]:
   d[v]-=1
   if d[v]==0:Q.append(v)
 assert len(O)==n
 R=[[{u},set(),set()] for u in range(n)]
 for u in reversed(O):
  for v in G[u][0]:
   for r in range(3):R[u][(r+1)%3]|=R[v][r]
 return R
def back(G):
 R=reach0(G);n=len(G);H=[[set() for _ in range(3)] for _ in range(n*3)]
 for u in range(n):
  for z in range(3):
   H[3*u+z][2].add(3*u+(z+1)%3)
   for b in (0,1):
    for v in R[u][(b-z)%3]:
     H[3*u+z][b].update(3*w for w in G[v][b+1])
 return H
def word(u,v,k):
 a=[]
 for i in range(k):a.append(str(3*(u%3)+v%3));u//=3;v//=3
 return ''.join(a)
G=[[set(),set(),{0}]];out=[]
for k in range(1,6):
 G=back(G);R=reach0(G)
 for u,es in enumerate(G):
  for b in (0,1):
   for v in es[b]:out.append((f'A{b}',word(u,v,k)))
  for r in range(3):
   for v in R[u][r]:
    if u!=v:out.append((f'C{r}',word(u,v,k)))
 print(k,len(G),len(out),flush=True)
for a,w in out:assert rank(w,'B' if a=='A1' else 'A')=='strict',(a,w)
json.dump(out,open('srs-aaa-babb/source/rel-training.json','w'))
