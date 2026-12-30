from itertools import product,permutations,combinations
from pathlib import Path
P=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b));H={0,4,8}
U=[i for i,p in enumerate(P) if all(D(p,P[h])>=2 for h in H)];assert len(U)==12
N=[sum(1<<j for j,y in enumerate(U) if D(P[x],P[y])==1) for x in U]
def bits(m):
 while m:b=m&-m;m^=b;yield b.bit_length()-1
C=set()
for m in range(1,4096):
 if m.bit_count()<2:continue
 q=m&-m;r=0
 while q:
  r|=q;n=0
  for j in bits(q):n|=N[j]
  q=n&m&~r
 if r!=m:continue
 W=list(bits(m))
 def color(i,c):
  if i==len(W):return True
  return any(all(x!=c[j] or D(P[U[W[i]]],P[U[W[j]]])==3 for j in range(i)) and color(i+1,c+[x]) for x in range(3 if i else 1))
 if color(0,[]):C.add(m)
assert len(C)==162
G=[]
for s in permutations(range(3)):
 for f,b in product((0,1),repeat=2):
  def g(i):
   x,y,z=P[i]
   if f and x:x=3-x
   if b:y,z=z,y
   return P.index((x,s[y],s[z]))
  assert {g(h) for h in H}==H
  G.append([U.index(g(i)) for i in U])
assert len(G)==24
def im(m,g):return sum(1<<g[i] for i in bits(m))
base=[]
for mass,n in [(56,3),(57,59),(58,739)]:
 bad={i:set() for i in range(n)}
 for l in Path(f'../scratch-cache/heavy-six-component-cover{mass}.log').read_text().splitlines():
  if l.startswith('badmask '):
   _,i,m=l.split();bad[int(i)].add(int(m))
 good=set().union(*(C-x for x in bad.values()));closure={im(m,g) for m in good for g in G}
 assert closure<=C
 forbidden=C-closure
 minimal=[m for m in forbidden if not any(n!=m and n&m==n for n in forbidden)]
 print('mass',mass,'any case',len(good),'prefix closure',len(closure),'universal forbidden',len(forbidden),'minimal',len(minimal),'by size',[(k,sum(m.bit_count()==k for m in minimal)) for k in range(2,7)])
 for m in sorted(minimal):
  a=tuple(U[i] for i in bits(m));print("bad",mass,*a)
  if mass==56:base.append(a)
I={p:i for i,p in enumerate(P)}
T={}
for pi in permutations(range(3)):
 for a,b,c in product(permutations(range(3)),repeat=3):
  G=[a,b,c];g=[I[tuple(G[j][p[pi[j]]] for j in range(3))] for p in P]
  hs=tuple(sorted(g[h] for h in H));T.setdefault(hs,g)
assert len(T)==54
assert len(base)==24
with open('../scratch-cache/heavy-component-universal-shapes.log','w') as out:
 for hs,g in sorted(T.items()):
  for m in base:
   v=sorted(g[i] for i in m);assert all(D(P[x],P[h])>=2 for x in v for h in hs)
   print('shape',*hs,*v,file=out)
print('global heavy shape clauses per projection',len(T)*len(base))
