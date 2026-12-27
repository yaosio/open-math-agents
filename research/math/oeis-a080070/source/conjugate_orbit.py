"""Memoized canonical forest representation in the rightmost-descent conjugacy.
F(U+[V])=[F^2(U)]+V and X_{n+1}=F(L+X_n)."""
from functools import lru_cache
# Intern: node = pair of (prefix forest of roots, final root's children).
# empty =0. This is a last-root cons tree. All functions use integer IDs.
nodes=[None];seen={}
def node(u,v):
    key=(u,v)
    if key not in seen:seen[key]=len(nodes);nodes.append(key)
    return seen[key]
L=node(0,0)
@lru_cache(None)
def concat(u,v):
    if not v:return u
    a,b=nodes[v]
    return node(concat(u,a),b)
@lru_cache(None)
def F(x):
    if not x:return 0
    u,v=nodes[x]
    return concat(node(0,F(F(u))),v)
@lru_cache(None)
def M(x):
    if not x:return 0
    u,v=nodes[x]
    return concat(node(0,M(u)),M(v))
@lru_cache(None)
def D(x):
    if not x:return 0
    u,v=nodes[x]
    return concat(node(0,D(M(u))),D(v))
@lru_cache(None)
def size(x):
    if not x:return 0
    a,b=nodes[x];return 1+size(a)+size(b)
@lru_cache(None)
def leafcount(x):
    if not x:return 0
    a,b=nodes[x];return leafcount(a)+(leafcount(b) if b else 1)
@lru_cache(None)
def rootcount(x):
    if not x:return 0
    return 1+rootcount(nodes[x][0])
@lru_cache(None)
def depthsum(x):
    if not x:return 0
    a,b=nodes[x];return depthsum(a)+depthsum(b)+size(b)
def marks(N):
    x=t=0
    for n in range(1,N+1):
        t=concat(L,M(t))
        x=F(concat(L,x))
        assert D(t)==x and size(x)==n
        assert (rootcount(x)==1)==(nodes[t][1]==0)
        yield n,x,rootcount(x)==1
if __name__=='__main__':
 import sys,time
 s=time.time();m=0
 for n,x,mark in marks(int(sys.argv[1])):
  m+=mark
  if n%100==0:print(n,m,'nodes',len(nodes),'time',time.time()-s,flush=True)
