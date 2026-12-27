"""Join all marked q16 T populations for every classified S15 plane quotient."""
import itertools,collections,json,time
A=json.load(open('a49-19-root8-orbits.json'));L=open('a49-19-root8-spectrum.log').read()
P={};rows=[]
for l in L.splitlines():
 if l.startswith('KEEP '): rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  s=l.split();i,c=int(s[1]),int(s[3]);assert len(rows)==int(s[10])
  if rows and 0 not in A[i]:
   C=collections.Counter(A[i])
   N=[n for n in rows if 4<=n[0]<=7 and all(n[j]<=8-C[j]for j in range(1,16))]
   if N:P[i,c]=N
  rows=[]
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
D={}
for i,c in P:
 for g in G:
  k=(tuple(sorted(g[v]for v in A[i])),g[c])
  if k not in D:D[k]=(i,c,g)
W={k:[tuple(sum(n*(-1)**((u&v).bit_count()%2)for v,n in enumerate(N))for u in range(16))for N in rows if N[0]>=4]for k,rows in P.items()}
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
def tables(S,cent):
 Q=set(S);out=[]
 for a,b,c in itertools.combinations(S,3):
  d=a^b^c
  if d not in Q or d<=c:continue
  B,f=kernel_basis(a,b,c);cols=tuple(sorted(f[x]for x in S if f[x]));assert len(cols)==11
  if (cols,f[cent])not in D:return None
  i,z,g=D[cols,f[cent]];U=[u for u in range(1,128)if all((u&v).bit_count()%2==0 for v in B[:3])]
  order=[]
  for u in U:
   v=sum(((u&b).bit_count()%2)<<j for j,b in enumerate(B[3:]))
   order.append(sum(((v&g[1<<j]).bit_count()%2)<<j for j in range(4)))
  rows={tuple(r[w]for w in order)for r in W[i,z]}
  if not rows:return None
  out.append((U,list(rows)))
 return out
def solve(T):
 if T is None:return 'NO',0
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
 nodes=0;cap=False
 def dfs(Z,idx):
  nonlocal nodes,cap
  nodes+=1
  if nodes>100000:cap=True;return True
  if not idx:return True
  best=None
  for i in idx:
   U,R=T[i];C=[(k,Z[u])for k,u in enumerate(U)if u in Z];Q=[r for r in R if all(r[k]==v for k,v in C)]
   if not Q:return False
   if best is None or len(Q)<len(best[1]):best=i,Q
  i,Q=best;U=T[i][0]
  for r in Q:
   if dfs(Z|dict(zip(U,r)),idx-{i}):return True
  return False
 ok=dfs({},set(range(len(T))))
 return ('CAP' if cap else 'OPEN' if ok else 'NO'),nodes
C=collections.Counter();out=[]
for l in open('a49-19-shared-plane-independent-classify.log'):
 i=int(l.split()[0]);S=tuple(map(int,l.split(' S ')[1].split(' cent ')[0].strip(',').split(',')))
 cents=tuple(map(int,l.split(' cent ')[1].strip().strip(',').split(',')))
 o=[]
 for c in cents:
  T=tables(S,c);s,n=solve(T);C[s]+=1
  if s!='NO':o.append(c)
 if o:print('OPEN',i,S,'cent',o,flush=True);out.append((i,S,o))
 else:print('NO',i,flush=True)
print(C,'unmarked survivors',len(out),flush=True)
json.dump(out,open('a49-19-shared-plane-independent-spectrum-keep.json','w'))
