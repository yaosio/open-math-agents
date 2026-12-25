"""Safe partition growth using exact maximum-set hitting/merging in small groups."""
import sys,json,itertools,random,time
from pathlib import Path
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
N=[0]*2048
for i in range(2048):
 for j in range(i):
  if bad(i,j):N[i]|=1<<j;N[j]|=1<<i

def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
def mask(W):return sum(1<<w for w in W)
def neigh(S):return __import__('functools').reduce(int.__or__,(N[v]for v in ids(S)),0)
def maxsets(V,r,cap=100000):
 L=[]
 def rec(P,S,k):
  if not k:
   L.append((S,neigh(S)))
   if len(L)>cap:raise RuntimeError('maximum-set cap')
   return
  while P.bit_count()>=k:
   v=(P&-P).bit_length()-1;P&=~(1<<v)
   rec(P&~N[v],S|1<<v,k-1)
 rec(V,0,r);assert L;return L

src=sys.argv[1];dst=sys.argv[2]
d=json.load(open(src));old=d['old_blocks'];groups0=d.get('groups')or[{'words':W,'alpha':1}for W in d['clique_groups']]
G=[(mask(q['words']),q['alpha'],maxsets(mask(q['words']),q['alpha']))for q in groups0]
used=mask(w for b in old for w in b['words'])
for U,r,L in G:assert not used&U;used|=U
base=used.bit_count();remaining=((1<<2048)-1)&~used;start=time.monotonic()
def save():
 Path(dst).write_text(json.dumps({'old_blocks':old,'groups':[{'words':list(ids(U)),'alpha':r}for U,r,L in G],'union_size':used.bit_count()},indent=2))
def admissible(L,remaining):
 # x must neighbor at least one member of every maximum independent set.
 A=remaining
 for S,D in L:
  A&=D
  if not A:break
 return A
def greedy_clique(P):
 best=0
 for v in ids(P):
  q=1<<v;R=P&N[v]
  while R:
   x=max(ids(R),key=lambda u:(N[u]&R).bit_count());q|=1<<x;R&=N[x]
  if q.bit_count()>best.bit_count():best=q
 return best
for step in range(100):
 # Absorb a clique of candidates each individually hitting all maximum sets.
 best=(0,None,None)
 for i,(U,r,L)in enumerate(G):
  if U.bit_count()>45:continue
  A=admissible(L,remaining)
  if A:
   q=greedy_clique(A)
   if q.bit_count()>best[0]:
    try:NL=maxsets(U|q,r)
    except RuntimeError:continue
    best=(q.bit_count(),i,(U|q,r,NL,q))
 if best[0]:
  _,i,(U,r,L,q)=best[0],best[1],best[2];G[i]=(U,r,L);remaining&=~q;used|=q
  print('absorb',q.bit_count(),'union',used.bit_count(),'group',U.bit_count(),'alpha',r,'seconds',time.monotonic()-start,flush=True);save();continue
 # A pair's joint maximum sets are the compatible products. The baseline
 # gives at least one such product; cross edges may only remove products.
 merge=None;score=0
 for i,(U,r,L)in enumerate(G):
  for j in range(i):
   V,s,M=G[j]
   if (U|V).bit_count()>45 or r+s>5 or len(L)*len(M)>150000:continue
   # If no outside vertex hits both groups, there can be no novel absorption.
   hit=remaining&neigh(U)&neigh(V)
   if not hit:continue
   A=hit
   for x,D in L:
    for y,E in M:
     if not D&y:
      A&=D|E
      if not A:break
    if not A:break
   if A:
    q=greedy_clique(A)
    if q.bit_count()>score:
     try:NL=maxsets(U|V|q,r+s)
     except RuntimeError:continue
     score=q.bit_count();merge=(i,j,U|V|q,r+s,NL,q)
 if not merge:break
 i,j,U,r,L,q=merge;G.pop(i);G.pop(j);G.append((U,r,L));remaining&=~q;used|=q
 print('merge added',q.bit_count(),'union',used.bit_count(),'group',U.bit_count(),'alpha',r,'seconds',time.monotonic()-start,flush=True);save()
print('FINAL safe union',used.bit_count(),'added',used.bit_count()-base,'groups',len(G),flush=True)
save()
