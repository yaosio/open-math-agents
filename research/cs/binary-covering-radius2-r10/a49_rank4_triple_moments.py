"""Simultaneous integer fourth-moment feasibility of surviving rank4 local profiles."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import time,json,re
K=16;M=64;coef=12288
def chi(u,h):return 1-2*((u&h).bit_count()&1)
def q(u,typ):return ((u&1)!=0)*((u&2)!=0)^((u&4)!=0)*((u&8)!=0)^ (typ*((u&3).bit_count()&1))
def ceil(a,b):return -((-a)//b)
Jlist=[]
for n in (1,2,3,4):
 for B in combinations(range(1,K),n):
  S={0}
  for b in B:S|={x^b for x in S}
  if len(S)==1<<n and S not in Jlist:Jlist.append(S)
def solve(mask,d,typ):
 U=[u for u in range(K) if q(u,typ)]
 idx={u:i for i,u in enumerate(U)};N=len(U)
 f=[sum(chi(u,h) for h in range(K) if mask>>h&1)for u in range(K)]
 norms=[49+2*sum(chi(u,h)*d[h]for h in range(1,K))for u in range(K)]
 H=[];H3=[];L=[];R=[]
 for u in range(K):
  r=norms[u]-2*f[u]+1;t=f[u]-1
  if u not in idx:
   b=(M*r-(48**2 if u==0 else 0))//64
   diff=(M*t-(48 if u==0 else 0))//8
   pos=(b+diff)//2;neg=b-pos
   assert min(pos,neg,M-(u==0)-b)>=0
   H.append((49**4 if u==0 else 0)+M-(u==0)-b+pos*9**4+neg*7**4)
   H3.append((49**3 if u==0 else 0)+M-(u==0)-b+pos*9**3-neg*7**3)
  else:
   b=(r-16)//2
   lo=max(0,ceil(8*t+2*b-32,3));hi=min(b,(32+8*t+b)//3)
   assert lo<=hi
   L.append(lo);R.append(hi)
   H.append(15104*b+4352*t+22592)
   # W=+13,−11,+5,−3. At a=0, c=32+8t+b.
   c=32+8*t+b
   H3.append(-1331*b+125*c-27*(M-b-c))
 rows={}
 def add(J,b,cs,rhs):
  # Trivial group contributes with negative multiplicity b−1 or −1.
  cc=tuple(cs.count(u)-rhs.count(u)for u in U)
  # caller provides RHS numerical bound separately
 def row(A,B,c): # sum A H - sum B H <= c. arrays may include repeated u
  v=tuple(A.count(u)-B.count(u)for u in U)
  s=c-sum(H[u]for u in A)+sum(H[u]for u in B)
  rhs=s//coef
  rows[v]=min(rows.get(v,10**20),rhs)
 for J in Jlist:
  b=len(J);m=1024//b;D=sum(d[h]for h in J);Ann=[u for u in range(K)if all(chi(u,h)==1 for h in J)]
  n0=49+2*D
  shift=-m*n0*n0-8*b*m*(1176-D)+4*b*b*m*(m-1)
  seen=set(Ann);sg=[]
  for u in range(1,K):
   if u in seen:continue
   C=[u^v for v in Ann];seen.update(C)
   n=49+2*sum(chi(u,h)*d[h]for h in J);sg.append(n*n)
   row(C,Ann,shift+m*n*n)
  row([u for u in range(K)if u not in Ann],Ann*(b-1),(b-1)*shift+m*sum(sg))
 # Total e squared bound and nonnegative via global Fourier. A49 e mass153.
 # H_all/1024=49²+4Σ_{g≠0}m_g². Pair multiplicity cap10 implies e_g≤9.
 # Σ m_g²=1023+2*153+Σe², with 153≤Σe²≤9*153.
 row(list(range(K)),[],1024*(49**2+4*(1023+2*153+9*153)))
 row([],list(range(K)),-1024*(49**2+4*(1023+2*153+153)))
 # Triple counts at K points from exact cubic moments, and lower bound
 # from known pairs in each K-fibre.
 O=[h for h in range(K)if mask>>h&1]
 mo=Counter(x^y for x,y in combinations(O,2))
 tr=Counter(x^y^z for x,y,z in combinations(O,3))
 parity=None
 for h in range(K):
  v=tuple(chi(u,h)for u in U)
  const=sum(chi(u,h)*H3[u]for u in range(K))
  if const%1024:return False,0
  const//=1024
  # Number of triples of distinct points, with exactly one origin point,
  # or all three in the origin, gives a verified lower bound.
  bound=max(98+47*(h in O),145*(h in O)+6*(tr[h]+sum(d[h^x]-mo[h^x]for x in O if x!=h)))
  vv=tuple(-c for c in v);bb=(const-bound)//3
  rows[vv]=min(rows.get(vv,10**20),bb)
  z=145*(h in O)-const
  if z%3:return False,0
  p=(z//3)%2
  if parity is not None and parity!=p:return False,0
  parity=p
 # Exact propagation (linear integer inequalities only).
 cons=[]
 for v,B in rows.items():
  if not any(v):
   if B<0:return False,0
   continue
  cons.append(([(j,c)for j,c in enumerate(v)if c],B))
 nodes=0
 def dfs(lo,hi):
  nonlocal nodes
  nodes+=1
  while True:
   changed=False
   for terms,B in cons:
    sm=sum(c*(lo[j]if c>0 else hi[j])for j,c in terms)
    if sm>B:return None
    for j,c in terms:
     if c>0:
      v=lo[j]+(B-sm)//c
      if v<hi[j]:hi[j]=v;changed=True
     else:
      v=hi[j]-(B-sm)//(-c)
      if v>lo[j]:lo[j]=v;changed=True
   if not changed:break
  ids=[j for j in range(N)if lo[j]<hi[j]]
  if not ids:return lo if sum(lo)%2==parity else None
  i=min(ids,key=lambda k:hi[k]-lo[k])
  for v in range(lo[i],hi[i]+1):
   l=lo[:];h=hi[:];l[i]=h[i]=v
   out=dfs(l,h)
   if out is not None:return out
  return None
 out=dfs(L[:],R[:])
 return out,nodes
if __name__=='__main__':
 for typ,name in [(0,'hyperbolic'),(1,'elliptic')]:
  st=time.monotonic();stats=Counter();surv=[]
  for line in Path(f'rank4-{name}-profiles.txt').read_text().splitlines():
   mat=re.match(r'survivor mask=(\d+) d=([0-9,]+)',line)
   if not mat:continue
   mask=int(mat[1]);d=[0]+list(map(int,mat[2].strip(',').split(',')))
   out,nodes=solve(mask,d,typ);stats['profiles']+=1;stats['nodes']+=nodes
   if out is None or out is False:stats['excluded']+=1
   else:
    stats['remain']+=1;surv.append({'mask':mask,'d':d,'a':out})
  print(name,stats,'seconds',time.monotonic()-st,flush=True)
  Path(f'rank4-{name}-triple-survivors.json').write_text(json.dumps(surv))
