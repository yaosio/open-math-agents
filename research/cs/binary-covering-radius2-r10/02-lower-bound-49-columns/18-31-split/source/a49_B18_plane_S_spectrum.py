"""Join T spectra from all exact 16-cell projections around a fixed B plane."""
import itertools,collections,json,time,re
A=json.load(open('a49-B18-root8-k4-full-orbits.json'));L=open('a49-B18-root8-dual-interval.log').read()
P={};rows=[]
for l in L.splitlines():
 if l.startswith('KEEP '): rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  i=int(l.split()[1]);assert len(rows)==int(l.split()[10])
  if rows and 0 not in A[i]:P[i]=rows
  rows=[]
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
# Each allowed multiset has one representative isomorphism, complete set of T populations transported.
D={}
for i in P:
 for g in G:
  k=tuple(sorted(g[v]for v in A[i]))
  if k not in D:D[k]=(i,g)
def kernel_basis(a,b,c):
 B=[a,b,c];S={0,a,b,c,a^b,a^c,b^c,a^b^c}
 for v in (1,2,4,8,16,32,64):
  if v in S:continue
  B.append(v);S|={x^v for x in S}
 assert len(B)==7
 proj={}
 for m in range(128):
  x=0
  for i,v in enumerate(B):
   if m>>i&1:x^=v
  proj[x]=m>>3
 return B,proj
def tables(S):
 Q=set(S);out=[];seen=set()
 for a,b,c in itertools.combinations(S,3):
  d=a^b^c
  if d not in Q or d<=c:continue
  K=tuple(sorted([a,b,c,d]))
  if K in seen:continue
  seen.add(K)
  B,f=kernel_basis(a,b,c);cols=tuple(sorted(f[x]for x in S if f[x]));assert len(cols)==10
  i,g=D[cols];U=[u for u in range(1,128)if all((u&v).bit_count()%2==0 for v in B[:3])]
  order=[]
  for u in U:
   v=sum(((u&b).bit_count()%2)<<j for j,b in enumerate(B[3:]))
   # character on original rep under g maps by dual g^T
   w=sum(((v&g[1<<j]).bit_count()%2)<<j for j in range(4))
   order.append(w)
  rows=set()
  for n in P[i]:
   W=[sum(x*(-1)**((u&j).bit_count()%2)for j,x in enumerate(n))for u in range(16)]
   rows.add(tuple(W[w]for w in order))
  out.append((U,list(rows)))
 return out
def solve(T):
 # Arc consistency: intersect patterns on shared characters.
 T=[(U,R[:])for U,R in T];change=True
 while change:
  change=False
  for i,(U,R)in enumerate(T):
   for j,(V,Q)in enumerate(T):
    if i==j:continue
    C=sorted(set(U)&set(V))
    if not C:continue
    a=[U.index(c)for c in C];b=[V.index(c)for c in C]
    F={tuple(q[k]for k in b)for q in Q}
    R1=[r for r in R if tuple(r[k]for k in a)in F]
    if not R1:return 'NO',0
    if len(R1)<len(R):R=R1;T[i]=(U,R);change=True
 # Backtrack with MRV. Stop at first compatible combination (not necessarily full feasible T).
 nodes=0
 def dfs(Z,idx):
  nonlocal nodes
  nodes+=1
  if not idx:return True
  best=None
  for i in idx:
   U,R=T[i]
   C=[(k,Z[u])for k,u in enumerate(U)if u in Z]
   Q=[r for r in R if all(r[k]==v for k,v in C)]
   if not Q:return False
   if best is None or len(Q)<len(best[1]):best=i,Q
  i,Q=best;U=T[i][0]
  for r in Q:
   if dfs(Z|dict(zip(U,r)),idx-{i}):return True
  return False
 ok=dfs({},set(range(len(T))))
 return ('OPEN' if ok else 'NO'),nodes
H=[tuple(sorted(map(int,l[5:].strip().strip(',').split(','))))for l in open('a49-B18-plane-S-keep.log')]
H=sorted(set(H));print('distinct normalized',len(H),flush=True)
C=collections.Counter()
for S in H:
 T=tables(S);s,n=solve(T);C[s]+=1
 if s=='OPEN':print(s,S,'planes',len(T),'nodes',n,flush=True)
print(C,flush=True)
