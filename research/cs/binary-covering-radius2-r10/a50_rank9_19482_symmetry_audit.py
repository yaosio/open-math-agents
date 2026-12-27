import itertools,collections
a=list(map(int,next(l for l in open('a50-rank9-best-q8-cut.in')if l.startswith('19482 ')).split()))
T=a[12:21];o=[None]+a[21:];assert len(T)==9 and len(o)==8
basis=[0];span={0};x=T[0]
for i,p in enumerate(T):
 z=p^x
 if z not in span:basis.append(i);span|={y^z for y in span}
assert len(basis)==7
R=[0]*64
for m in range(64):
 for j in range(6):
  if m>>j&1:R[m]^=T[basis[j+1]]^T[basis[0]]
inv={v:i for i,v in enumerate(R)}
coef=[inv[v^T[basis[0]]]for v in T]
G=[]
for a,b,c in itertools.product(range(1,8),repeat=3):
 if len({0,a,b,c,a^b,a^c,b^c,a^b^c})==8:G.append([(a if y&1 else 0)^(b if y&2 else 0)^(c if y&4 else 0)for y in range(8)])
examples={};aut=0;orbit=[set([i])for i in range(8)];count=0
for p in itertools.permutations(range(9)):
 a=T[p[basis[0]]];B=[T[p[j]]^a for j in basis[1:]]
 def f(z):
  m=inv[z];v=0
  for j in range(6):
   if m>>j&1:v^=B[j]
  return v
 if any(f(T[i]^T[basis[0]])!=T[p[i]]^a for i in range(9)):continue
 # T0 spans U so any permutation preserving all affine relations yields invertible affine map.
 aut+=1;trans=a^f(T[basis[0]])
 mapped=[0]+[f(o[y])^trans for y in range(1,8)]
 for M in G:
  S=[mapped[1]^o[M[1]],mapped[2]^o[M[2]],mapped[4]^o[M[4]]]
  if all(mapped[y]^(S[0]if y&1 else 0)^(S[1]if y&2 else 0)^(S[2]if y&4 else 0)==o[M[y]]for y in range(1,8)):
   count+=1
   for i in range(8):orbit[i].add(M[i])
   for e in (6,7):
    if M[e]==1 and e not in examples:examples[e]=(list(p),list(M),list(S),trans,list(B))
print('T0',T,'outside',o,'affine automorphisms',aut,'extensions',count)
print('orbits',sorted(set(tuple(sorted(x))for x in orbit)))

for e,(p,M,S,a,B) in sorted(examples.items()):
 def act(u,y):
  m=inv[u];v=a
  for j in range(6):
   if m>>j&1:v^=B[j]
  for j in range(3):
   if y>>j&1:v^=S[j]
  return v,M[y]
 TT={(u,0)for u in T}|{(o[y],y)for y in range(1,8)}
 assert {act(u,y)for u,y in TT}==TT
 assert len({act(u,y)for u in range(64)for y in range(8)})==512
 assert M[e]==1
 print('sep',e,'->1','basis images',B,'a',a,'M',M,'S',S)
