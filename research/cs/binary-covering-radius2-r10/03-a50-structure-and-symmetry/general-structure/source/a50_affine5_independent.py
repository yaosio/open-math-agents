"""Independent exact small checks for the affine-span-five 16/34 exclusion."""
from itertools import combinations
from collections import Counter
# T quotient by its period group: graphs over 3 bits with no nonzero period.
count=0
for f in range(256):
 T={x|((f>>x&1)<<3) for x in range(8)}
 if any({x^g for x in T}==T for g in range(1,16)):continue
 count+=1
 assert [g for g in range(16)if T.isdisjoint({x^g for x in T})]==[8]
 for a,b in combinations(range(1,16),2):
  if 8 in (a,b,a^b):continue
  assert len(T|{x^a for x in T}|{x^b for x in T})<16
print('aperiodic graph shapes with no triple noncomplement cover',count)
# Scalar bent truth tables on 4 bits are exactly quadratics of nonsingular polar.
bent=0
for mask in range(1<<16):
 if not all(sum(1 if ((mask>>x)^(mask>>(x^d)))&1 else -1 for x in range(16))==0 for d in range(1,16)):continue
 bent+=1
 anf=[(mask>>x)&1 for x in range(16)]
 for i in range(4):
  for x in range(16):
   if x>>i&1:anf[x]^=anf[x^(1<<i)]
 assert all(not anf[x] or x.bit_count()<=2 for x in range(16))
print('scalar bent tables, all quadratic',bent)
# classify ordered pairs of alternating forms by GL4.
E=[(i,j)for i in range(4)for j in range(i)]
def bil(m,x,y):return sum((m>>k&1)*(((x>>i&1)*(y>>j&1))^((x>>j&1)*(y>>i&1)))for k,(i,j) in enumerate(E))%2
def good(m):return all(any(bil(m,x,1<<i)for i in range(4))for x in range(1,16))
G=[m for m in range(64)if good(m)];H={(a,b)for a in G for b in G if good(a^b)}
gen=[]
for i in range(3):
 V=[1<<j for j in range(4)];V[i],V[i+1]=V[i+1],V[i];gen.append(V)
for i in range(4):
 for j in range(4):
  if i!=j:V=[1<<k for k in range(4)];V[i]^=1<<j;gen.append(V)
def transform(m,V):return sum(bil(m,V[i],V[j])<<k for k,(i,j) in enumerate(E))
orbits=[]
for r in sorted(H):
 if r not in H:continue
 H.remove(r);Q=[r]
 for a,b in Q:
  for V in gen:
   w=(transform(a,V),transform(b,V))
   if w in H:H.remove(w);Q.append(w)
 orbits.append((r,len(Q)))
assert len(orbits)==1 and orbits[0][1]==336
print('vectorial bent polar pairs',orbits)
# independent color constraint search: maintain allowable 4-tuples per cell.
# Static natural variable order deliberately differs from C++ ordering.
def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return z
from itertools import product
GOOD=[(a,b,c,d)for a,b,c,d in product(range(4),repeat=4)if a!=b and ((a==c and b==d)or(a==d and b==c))]
def constraints(f):
 L=[]
 for d in range(1,16):
  for v in range(4):
   A=[(a,a^d)for a in range(16)if a<(a^d) and f[a]^f[a^d]==v]
   if len(A)==2:L.append((d,v,A[0]+A[1]))
 return L
def check(C):
 nodes=0;co=[-1]*16
 incident=[[]for _ in range(16)]
 for _,_,ps in C:
  for p in ps:incident[p].append(ps)
 def dfs(i,n):
  nonlocal nodes
  nodes+=1
  if i==16:return True
  for a in range(min(4,n+1)):
   co[i]=a
   if all(any(all(co[p]==-1 or co[p]==v for p,v in zip(ps,T))for T in GOOD)for ps in incident[i]):
    if dfs(i+1,max(n,a+1)):return True
   co[i]=-1
  return False
 assert not dfs(0,0)
 return nodes
f=[mul(y&3,y>>2)for y in range(16)];C=constraints(f);nodes=0
for s,t,u in product(range(4),range(16),range(4)):
 U=[(d,v,p)for d,v,p in C if v!=(f[d]^s) and v!=(f[t]^f[t^d]^u)]
 nodes+=check(U)
print('balanced 256 cases, independent nodes',nodes)
nodes=0
for sigma in range(1,4):
 g=f.copy();g[0]^=sigma;nodes+=check(constraints(g))
print('one-point-modified bent three cases, independent nodes',nodes)
