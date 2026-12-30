from itertools import product,combinations
from collections import Counter
P=list(product(range(3),repeat=3));D=[[sum(a!=b for a,b in zip(p,q)) for q in P] for p in P]
adj=[sum(1<<j for j in range(27) if D[i][j]==1) for i in range(27)]
def bits(m):
 while m:b=m&-m;m^=b;yield b.bit_length()-1
def coloring(m):
 a=next(bits(m));b=next(bits(adj[a]&m));C={a:0,b:1};stack=[(a,b),(b,a)]
 while stack:
  u,v=stack.pop()
  for w in bits(adj[v]&m&~(1<<u)):
   q=3-C[u]-C[v]
   if w in C:
    if C[w]!=q:return None
   else:C[w]=q;stack.append((v,w))
 if len(C)!=m.bit_count() or any(C[i]==C[j] and D[i][j]<=2 for i,j in combinations(C,2)):return None
 return C
def cap(p,C):
 state=[0]*3
 for q,c in C.items():
  if D[p][q]<=2:state[c]=max(state[c],3-D[p][q])
 if sorted(state) in ([1,2,2],[2,2,2]):return 3
 if sorted(state)==[1,1,2]:return 5
 return 9
good={1<<i for i in range(27)};witness={p:[] for p in range(27)}
for k in range(2,11):
 nxt=set()
 for m in good:
  n=0
  for i in bits(m):n|=adj[i]
  for j in bits(n&~m):nxt.add(m|1<<j)
 good=set()
 for m in sorted(nxt):
  C=coloring(m)
  if C is None:continue
  good.add(m)
  for p in range(27):
   if m>>p&1:continue
   b=cap(p,C)
   if b>=9 or any(q&m==q and c<=b for q,c in witness[p]):continue
   witness[p].append((m,b))
 print('size',k,'connected feasible',len(good))
 if not good:break
assert not good
T=[(p,b,tuple(bits(m))) for p,ws in witness.items() for m,b in ws]
print('capacity templates',Counter((b,len(m)) for p,b,m in T))
for p,b,m in T:print('cap',p,b,*m)
