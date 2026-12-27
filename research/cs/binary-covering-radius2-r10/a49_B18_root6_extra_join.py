"""Exact common spectrum join for root6 B32 candidate orbits."""
import itertools,collections,json,re,time
R=json.load(open('a49-18-root7-orbits.json'));L=open('a49-18-root7-spectrum.log').read();P={};rows=[]
for l in L.splitlines():
 if l.startswith('KEEP '):rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  s=l.split();assert len(rows)==int(s[10]);i=int(s[1])
  if rows:P[i]=rows
  rows=[]
A=[tuple(a)for a,c in json.load(open('a49-18-root6-orbits.json'))]
def quotient(a,v):
 p=(v&-v).bit_length()-1
 def f(x):
  y=x^(v if x>>p&1 else 0);return (y&((1<<p)-1))|((y>>(p+1))<<p)
 return tuple(sorted(f(x)for x in a if x!=v)),p
wanted={quotient(a,v)[0]for a in A for v in a};D={}
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  S={0,a,b,a^b}
  for c in set(range(16))-S:
   U=S|{x^c for x in S}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
for i in P:
 for g in G:
  k=tuple(sorted(g[v]for v in R[i]))
  if k in wanted and k not in D:D[k]=(i,g)
 if len(D)==len(wanted):break
assert set(D)==wanted
W={i:[tuple(sum(n*(-1)**((u&v).bit_count()%2)for v,n in enumerate(N))for u in range(16))for N in rows]for i,rows in P.items()}
def tables(a):
 T=[]
 for v in a:
  k,p=quotient(a,v);i,g=D[k]
  U=[u for u in range(1,32)if (u&v).bit_count()%2==0]
  order=[]
  for u in U:
   v1=(u&((1<<p)-1))|((u>>(p+1))<<p)
   order.append(sum(((v1&g[1<<j]).bit_count()%2)<<j for j in range(4)))
  T.append((U,list({tuple(r[j]for j in order)for r in W[i]})))
 return T
def solve(a,T):
 B=collections.Counter(a);B[0]+=6
 # Arc consistency removes incompatible projection rows.
 change=True
 while change:
  change=False
  for i,(U,R)in enumerate(T):
   for j,(V,Q)in enumerate(T):
    if i==j:continue
    C=sorted(set(U)&set(V));a1=[U.index(c)for c in C];b=[V.index(c)for c in C]
    F={tuple(q[k]for k in b)for q in Q}
    R1=[r for r in R if tuple(r[k]for k in a1)in F]
    if not R1:return 'NO',0,0
    if len(R1)<len(R):R=R1;T[i]=(U,R);change=True
 nodes=valid=0;cap=False
 def dfs(Z,idx):
  nonlocal nodes,valid,cap
  nodes+=1
  if nodes>1000000:cap=True;return True
  if not idx:
   U=[u for u in range(1,32)if u not in Z]
   ds=[]
   for u in U:
    lim=13-abs(sum(n*(-1)**((u&v).bit_count()%2)for v,n in B.items()))
    ds.append([y for y in range(-13,12,4)if abs(y)<=lim])
   for yy in itertools.product(*ds):
    X=Z|dict(zip(U,yy));N=[sum(X[u]*(-1)**((u&v).bit_count()%2)for u in range(32))for v in range(32)]
    if any(n<0 or n%32 for n in N):continue
    Tn=[n//32 for n in N]
    if all(sum(n*Tn[i^v]for v,n in B.items())>=16 for i in range(32)):
     valid+=1;print('KEEP',Tn,flush=True)
   return False
  best=None
  for i in idx:
   U,R=T[i];C=[(k,Z[u])for k,u in enumerate(U)if u in Z]
   Q=[r for r in R if all(r[k]==v for k,v in C)]
   if not Q:return False
   if best is None or len(Q)<len(best[1]):best=i,Q
  i,Q=best;U=T[i][0]
  for r in Q:
   if dfs(Z|dict(zip(U,r)),idx-{i}):return True
  return False
 dfs({0:31},set(range(len(T))))
 return ('CAP' if cap else 'OPEN' if valid else 'NO'),nodes,valid
L=open('a49-18-root6-extra-spectrum.log').read();P2={};rows=[]
for l in L.splitlines():
 if l.startswith('KEEP '):rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
 if l.startswith('PROFILE '):
  s=l.split();assert len(rows)==int(s[10]);P2[int(s[1])]=rows;rows=[]
assert len(P2)==38
def extra(i,a):
 out=[]
 for v in range(1,32):
  if v in a:continue
  p=(v&-v).bit_length()-1
  U=[u for u in range(1,32)if (u&v).bit_count()%2==0]
  order=[(u&((1<<p)-1))|((u>>(p+1))<<p)for u in U]
  rows={tuple(sum(n*(-1)**((j&w).bit_count()%2)for j,n in enumerate(N))for w in order)for N in P2[32*i+v]}
  out.append((U,list(rows)))
 return out
for i,a in enumerate(A):
 if i not in (6,18):continue
 t=time.monotonic();status,n,v=solve(a,tables(a)+extra(i,a));print(i,status,'nodes',n,'valid',v,'sec',round(time.monotonic()-t,3),flush=True)
