"""Exact proof of maximal H8's missing perfect-tail ball cap22.
Prefix000 excluded; tail missing center or one of eight leaves.
For each leaf direction, same-axis two signs require prefix min2 and
distinct signs across every distance-two edge; hence bipartite D2 graph.
Cover occupied prefixes by four disjoint such masks. No external input.
"""
from itertools import product,combinations
from functools import lru_cache
P=list(product(range(3),repeat=3));wt=lambda x:sum(bool(a) for a in x)
D=[[sum(x!=y for x,y in zip(a,b)) for b in P] for a in P];F=list(range(1,27));C=[]
def ok(A):
 col={}
 for a in A:
  if a in col:continue
  col[a]=0;stack=[a]
  while stack:
   x=stack.pop()
   for y in A:
    if x==y:continue
    d=D[x][y]
    if d==1:return False
    if d==2:
     if y in col:
      if col[y]==col[x]:return False
     else:col[y]=1-col[x];stack.append(y)
 return True
def rec(A,L):
 assert len(A)<=6,("direction could contain seven",A)
 C.append((sum(1<<x for x in A),tuple(sum(wt(P[x])==i for x in A) for i in (1,2,3))))
 for i,x in enumerate(L):
  B=A+[x]
  if ok(B):rec(B,[y for y in L[i+1:] if D[x][y]>=2])
rec([],F);assert len(C)==2389
G={v for m,v in C};le=lambda x,y:all(a<=b for a,b in zip(x,y))
G={x for x in G if not any(x!=y and le(x,y) for y in G)}
assert G=={(0,3,2),(0,6,0),(1,3,0),(2,2,2)}
V={tuple(min(s,sum(x[i] for x in v)) for i,s in enumerate((6,12,8))) for v in product(G,repeat=4)}
V={x for x in V if not any(x!=y and le(x,y) for y in V)}
assert V=={(0,12,8),(2,11,8),(4,10,8),(6,9,8),(6,12,6)}
L=[[] for x in P]
for m,v in C:
 for i in F:
  if m>>i&1:L[i].append(m)
for x in F:L[x].sort(key=int.bit_count,reverse=True)
@lru_cache(None)
def f(U,k):
 if not U:return True
 if U.bit_count()>6*k or k==0:return False
 lower=max(1,U.bit_count()-6*(k-1));x=min([i for i in F if U>>i&1],key=lambda i:sum(m&U==m and m.bit_count()>=lower for m in L[i]))
 return any(f(U^m,k-1) for m in L[x] if m&U==m and m.bit_count()>=lower)
sets=[[i for i in F if wt(P[i])==j] for j in (1,2,3)]
cases={x for x in product(range(7),range(13),range(9)) if sum(x)>=23 and any(le(x,v) for v in V)}
assert cases=={(6,12,6),(6,12,5),(6,11,6),(5,12,6),(6,9,8)}
for x in sorted(cases|{(6,12,4),(6,11,5)},reverse=True):
 ct=0
 for A in product(*(combinations(S,n) for S,n in zip(sets,x))):
  ct+=1;U=sum(1<<i for S in A for i in S);assert not f(U,4),(x,A)
 print('excluded',x,'literal targets',ct,flush=True)
x=(6,10,6);found=False
for A in product(*(combinations(S,n) for S,n in zip(sets,x))):
 if f(sum(1<<i for S in A for i in S),4):found=True;break
assert found
print('attainable no-center 22 profile',x,'cache',f.cache_info(),flush=True)
# If any missing-tail center occurs, six adjacent prefixes excluded, at
# most one of these is the already absent prefix000; total <=26-5=21.
print('missing ball capacity exactly22; seven same-direction prefixes excluded by exact DFS')
