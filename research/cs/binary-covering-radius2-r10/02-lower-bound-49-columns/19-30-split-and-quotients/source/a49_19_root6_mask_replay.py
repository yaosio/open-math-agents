"""Exact packed common-spectrum join for 19/30 Sidon core-six cases."""
import itertools,collections,json,time,functools,numpy as np
from a49_19_core6_linear_check import check
import subprocess
worker=subprocess.Popen(['/tmp/a4919maskcheck'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
serial=0
def signed(S,N):
 global serial
 serial+=1
 worker.stdin.write(' '.join(map(str,[serial,*S,*N]))+'\n');worker.stdin.flush()
 while True:
  line=worker.stdout.readline().strip();assert line
  if line.startswith('WITNESS '):
   print('ACTUAL',line,flush=True);continue
  a=line.split();assert int(a[0])==serial,line
  return a[a.index('result')+1]
A={};P={}
for n,filename,log in ((12,'a49-19-root7-orbits.json','a49-19-root7-k4-spectrum.log'),(11,'a49-19-root8-orbits.json','a49-19-root8-spectrum.log')):
 for i,a in enumerate(json.load(open(filename))):A[n,i]=a
 rows=[]
 for l in open(log):
  if l.startswith('KEEP '):rows.append(tuple(map(int,l[5:].strip().strip(',').split(','))))
  if l.startswith('PROFILE '):
   s=l.split();i,c=int(s[1]),int(s[3]);assert len(rows)==int(s[10])
   if rows:P[n,i,c]=rows
   rows=[]
R=[(i,tuple(S),tuple(c for c,status,n in C))for i,S,C in json.load(open('a49-19-root6-signed-keep.json'))]
def projection(v):
 p=(v&-v).bit_length()-1
 def f(x):
  y=x^(v if x>>p&1 else 0);return (y&((1<<p)-1))|((y>>(p+1))<<p)
 return p,f
wanted=set()
for i,S,C in R:
 for v in sorted(set(S)):
  p,f=projection(v);k=tuple(sorted(f(x)for x in S if x!=v))
  wanted|={(k,f(c))for c in C}
G=[]
for a in range(1,16):
 for b in set(range(16))-{0,a}:
  V={0,a,b,a^b}
  for c in set(range(16))-V:
   U=V|{x^c for x in V}
   for d in set(range(16))-U:
    G.append(tuple((a if x&1 else 0)^(b if x&2 else 0)^(c if x&4 else 0)^(d if x&8 else 0)for x in range(16)))
D={}
# loop each unmarked profile once, then mark all surviving centroid choices
C=collections.defaultdict(list)
for n,i,c in P:C[n,i].append(c)
for (n,i),cs in C.items():
 for g in G:
  k=tuple(sorted(g[x]for x in A[n,i]))
  for c in cs:
   z=(k,g[c])
   if z in wanted and z not in D:D[z]=(n,i,c,g)
 if len(D)==len(wanted):break
assert set(D)==wanted
H=np.array([[(-1)**((u&v).bit_count()%2)for v in range(16)]for u in range(16)],dtype=np.int16)
W={k:(np.asarray(N,dtype=np.int16)@H+10)//2 for k,N in P.items()}
@functools.lru_cache(maxsize=4000)
def packed(n,i,z,order):
 # order is list of (32-cell char,16-cell representative char)
 R=W[n,i,z];out=set()
 for r in R:
  X=0
  for u,w in order:X|=int(r[w])<<(4*u)
  out.add(X)
 return tuple(out)
def tables(S,c):
 T=[]
 for v in sorted(set(S)):
  p,f=projection(v);k=tuple(sorted(f(x)for x in S if x!=v));n,i,z,g=D[k,f(c)]
  U=[u for u in range(1,32)if (u&v).bit_count()%2==0]
  order=[]
  for u in U:
   v1=(u&((1<<p)-1))|((u>>(p+1))<<p)
   order.append((u,sum(((v1&g[1<<j]).bit_count()%2)<<j for j in range(4))))
  m=sum(15<<(4*u)for u in U)
  T.append((m,packed(n,i,z,tuple(order))))
 return T
def solve(S,c,T,cap=100000):
 B=collections.Counter(S);B[0]+=6
 X=[sum(n*(-1)**((u&v).bit_count()%2)for v,n in B.items())for u in range(32)]
 dom={u:[y for y in range(-10,11,2)if abs(y)+abs(X[u])<=11 and (y-(30-2*((u&c).bit_count()%2)))%4==0]for u in range(1,32)}
 # Arc consistency using masked packed rows.
 change=True
 while change:
  change=False
  for i,(m,R)in enumerate(T):
   for j,(n,Q)in enumerate(T):
    if i==j:continue
    a=m&n
    F={q&a for q in Q};V=tuple(r for r in R if r&a in F)
    if not V:return 'NO',0,0,0,0,0
    if len(V)<len(R):R=V;T[i]=(m,R);change=True
 nodes=valid=tested=linearreject=signedreject=0;aborted=False
 def dfs(m,Z,idx):
  nonlocal nodes,valid,tested,linearreject,signedreject,aborted
  nodes+=1
  if nodes>cap:aborted=True;return True
  # T can independently translate so cell 0 is empty, maintaining centroid.
  # Test partial sum interval for that cell.
  lo=hi=30
  for u in range(1,32):
   if m>>(4*u)&15:y=2*(Z>>(4*u)&15)-10;lo+=y;hi+=y
   else:lo+=dom[u][0];hi+=dom[u][-1]
  if lo>0 or hi<0:return False
  if not idx:
   U=[u for u in range(1,32)if not(m>>(4*u)&15)]
   for yy in itertools.product(*(dom[u]for u in U)):
    V=Z
    for u,y in zip(U,yy):V|=((y+10)//2)<<(4*u)
    W=[30]+[2*(V>>(4*u)&15)-10 for u in range(1,32)]
    if sum(W)!=0:continue
    for h in (1,2,4,8,16):
     for j in range(0,32,2*h):
      for k in range(h):
       a,b=W[j+k],W[j+k+h];W[j+k],W[j+k+h]=a+b,a-b
    if any(v<0 or v%32 for v in W):continue
    N=[v//32 for v in W]
    if all(sum(n*N[i^v]for v,n in B.items())>=16 for i in range(32)):
     if tuple(N)!=min(tuple(N[i^u]for i in range(32))for u in range(32)if N[u]==0):continue
     ok,why=check(S,N,c)
     if not ok:linearreject+=1;continue
     tested+=1
     if tested>2000:aborted=True;return True
     r=signed(S,N)
     if r=='NO':signedreject+=1;continue
     if r=='CAP':aborted=True;print('LIFT CAP',N,flush=True);return True
     valid+=1;print('MASK OPEN',N,why,flush=True)
     return True # existence only; rerun full enumeration for small surviving families
   return False
  best=None
  for i in idx:
   n,R=T[i];a=m&n;V=[r for r in R if r&a==Z&a]
   if not V:return False
   if best is None or len(V)<len(best[1]):best=i,V
  i,V=best;n=T[i][0]
  for r in V:
   if dfs(m|n,Z|r,idx-{i}):return True
  return False
 dfs(0,0,set(range(len(T))))
 return ('CAP' if aborted else 'OPEN' if valid else 'NO'),nodes,valid,tested,linearreject,signedreject
out=[];C=collections.Counter()
for i,S,cs in R:
 t=time.monotonic();keep=[]
 for c in cs:
  s,n,v,nt,nl,ns=solve(S,c,tables(S,c));C[s]+=1;print('MARK',i,c,s,'tested',nt,'lin',nl,'signed reject',ns,'nodes',n,flush=True)
  if s!='NO':keep.append((c,s,n))
 print(i,'kept',keep,'sec',round(time.monotonic()-t,2),flush=True)
 if keep:out.append((i,S,keep))
print(C,'unmarked',len(out),flush=True)
json.dump(out,open('a49-19-root6-mask-replay-keep.json','w'))
