"""Exact graph consistency with plane-neighbor groups for five screened histograms.
Only graph abstractions necessary for genuine cross configurations; no actual codeword search.
"""
import json,itertools,collections,time
from math import comb

def allowed(E,h,d,sh):
 L=21 if E==98 else 23 if E==102 else 24 if E<=122 or h[3]==1 else 25
 if sh:L=min(L,19 if E==98 else 21 if E==102 else 22 if E<=110 else 23)
 r=4 if sh else 10
 base=17 if sh else 14
 C=list(h);C[3]-=1
 return {s for s in itertools.product(*(range(min(r,n)+1)for n in C))if sum(s)==r and all(x+y<=z for x,y,z in zip(s,d,C)) and base+sum(i*x for i,x in enumerate(s))+d[3]<=L}

# The imported module has a main loop in file; see isolated import patch below.
def partitions(n,lo=1):
 if n==0:yield ()
 for x in range(lo,n+1):
  for p in partitions(n-x,x):yield (x,)+p
def packings(counts):
 types=[p for p in itertools.product(range(5),repeat=2)if sum(p)==4]
 def rec(rem,start,P):
  yield P
  for j in range(start,len(types)):
   t=types[j]
   if all(x>=y for x,y in zip(rem,t)):yield from rec(tuple(x-y for x,y in zip(rem,t)),j,P+[t])
 yield from rec(counts,0,[])
def solve(S,h,P,cap=5_000_000):
 E=sum((i+1)**2*c for i,c in enumerate(h));r=sorted([i+2 for i,c in enumerate(h[:4])for _ in range(c)if i],reverse=True)
 n=len(r);light=h[0];D=[comb(v,2)for v in r]
 group=[-1]*n
 for k,t in enumerate(P):
  for v,m in zip([4,5],t):
   for i in [j for j in range(n)if r[j]==v and group[j]<0][:m]:group[i]=k
 deg=[D[i]-(6 if group[i]>=0 else 0)for i in range(n)]
 if min(deg)<0:return False,0
 allowed_edge=[0]*n
 for i in range(n):
  for j in range(n):
   if i!=j and deg[i]>0 and deg[j]>0 and(group[i]<0 or group[i]!=group[j]):allowed_edge[i]|=1<<j
 pats={}
 for i in range(n):
  if r[i]!=5:continue
  dble=tuple(sum(group[i]>=0 and group[i]==group[j] and i!=j and r[j]==v for j in range(n))for v in (2,3,4,5))
  ps=allowed(E,tuple(h[:4]),dble,int(group[i]>=0))
  # each pattern records counts of simple high neighbors, light fills remaining slots
  pats[i]=set(tuple(q[1:])for q in ps)
  if not pats[i]:return False,0
 blocks=[[i for i in range(n)if group[i]==j and r[i]==5]for j in range(len(P))]
 parts=[list(partitions(len(v)))for v in blocks]
 mask=[sum(1<<j for j in range(n)if r[j]==v)for v in (3,4,5)]
 nodes=0;aborted=False
 def feasible(yes,no):
  minlight=0;maxdeg=0
  for i in range(n):
   lo=yes[i].bit_count();hi=(allowed_edge[i]&~no[i]).bit_count()
   if lo>deg[i]:return False
   if i in pats:
    lows=[(yes[i]&m).bit_count()for m in mask];highs=[(allowed_edge[i]&~no[i]&m).bit_count()for m in mask]
    ps=[v for v in pats[i]if all(a<=b<=c for a,b,c in zip(lows,v,highs))]
    if not ps:return False
    hi=max(sum(v)for v in ps)
   else:hi=min(hi,deg[i])
   minlight+=deg[i]-hi;maxdeg+=hi
  return minlight<=light
 def assign(yes,no,i,target):
  # Fully decide simple neighbors of vertex i.
  if target&~allowed_edge[i]or yes[i]&~target or no[i]&target:return None
  y=yes.copy();z=no.copy()
  for j in range(n):
   if i==j:continue
   if target>>j&1:y[i]|=1<<j;y[j]|=1<<i
   else:z[i]|=1<<j;z[j]|=1<<i
  return y,z
 def force_edges(yes,no,es):
  y=yes.copy()
  for i,j in es:
   if group[i]>=0 and group[i]==group[j]:continue # already doubled, hence edge present
   if not(allowed_edge[i]>>j&1)or (no[i]>>j&1):return None
   y[i]|=1<<j;y[j]|=1<<i
  return y,no
 def internal(q,target):
  if q==1:yield [];return
  a,b,c,d=[i for i in range(n)if target>>i&1]
  match=[[(a,b),(c,d)],[(a,c),(b,d)],[(a,d),(b,c)]]
  edges=list(itertools.combinations([a,b,c,d],2))
  if q==2:yield from match
  elif q==3:yield edges
  else:
   # (a,b)=(2,2) gives two independent directions, exactly a 4-cycle.
   for m in match:yield [e for e in edges if e not in m]
   # (1,4)/(4,1) gives a whole doubled K4 (all r5).
   if group[a]>=0 and all(group[i]==group[a] and r[i]==5 for i in (a,b,c,d)):yield []
 def parity_ok(yes):
  leaves=[deg[i]-yes[i].bit_count()for i in range(n)]
  left=light-sum(leaves)
  if left<0 or left%2:return False
  labels=[];base=n
  for i,k in enumerate(leaves):
   labels.append(list(range(base,base+k)));base+=k
  allpos=list(range(base))
  def red(x,B):
   while x:
    b=x.bit_length()-1
    if b not in B:return x
    x^=B[b]
   return 0
  def add(x,B):
   x=red(x,B)
   if x:B[x.bit_length()-1]=x
  B={}
  for i,k in enumerate(leaves):
   if r[i] in (3,5):
    add(yes[i]^sum(1<<v for v in labels[i])^((1<<i)if r[i]==3 else 0),B)
  for p in range(len(P)):add(sum(1<<i for i in range(n)if group[i]==p),B)
  target=sum(1<<i for i in range(n,base))+sum(1<<i for i,x in enumerate(r)if x==4)
  def good(b):
   # Every represented shift is distinct. Odd support must have nonzero XOR.
   if left==0 and red(target,b)==0:return False
   seen=set()
   for i in allpos:
    v=red(1<<i,b)
    if v in seen:return False
    seen.add(v)
   return True
  if not good(B):return False
  def match(A):
   if not A:yield [];return
   x=A[0]
   for j in range(1,len(A)):
    for q in match(A[1:j]+A[j+1:]):yield [(x,A[j])]+q
  opts=[]
  for i in range(n):
   if r[i]!=4 or group[i]>=0 or yes[i].bit_count()<5:continue
   G=[j for j in range(n)if yes[i]>>j&1]+labels[i]
   assert len(G)==6
   op=set()
   for m in match(G):
    a,b,c=[(1<<u)^(1<<v)for u,v in m]
    q=(1<<m[0][0])^(1<<m[1][0])^(1<<m[2][0])^(1<<i)
    op.add((a^b,a^c,q));op.add((a^b,a^c,q^a))
   opts.append(list(op))
  mnode=0
  def rec(B,options):
   nonlocal mnode
   mnode+=1
   if mnode>5000:return True # conservative: keep leaf on CSP cap
   if not options:return True
   best=None
   for i,op in enumerate(options):
    V=[]
    for eqs in op:
     bb=B.copy()
     for z in eqs:add(z,bb)
     if good(bb):V.append(bb)
    if not V:return False
    if best is None or len(V)<len(best[1]):best=(i,V)
    if len(V)==1:break
   i,V=best
   for bb in V:
    if rec(bb,options[:i]+options[i+1:]):return True
   return False
  return rec(B,opts)
 def dfs(yes,no):
  nonlocal nodes,aborted
  nodes+=1
  if nodes>cap:aborted=True;return False
  if not feasible(yes,no):return False
  todo=[i for i in range(n)if allowed_edge[i]&~(yes[i]|no[i])]
  if not todo:
   return sum(deg)-sum(x.bit_count()for x in yes)<=light and parity_ok(yes)
  best=None
  for i in todo:
   free=allowed_edge[i]&~(yes[i]|no[i]);sub=free;opts=[]
   while True:
    v=yes[i]|sub
    if v.bit_count()<=deg[i] and (i not in pats or tuple((v&m).bit_count()for m in mask)in pats[i]):opts.append(v)
    if sub==0:break
    sub=(sub-1)&free
   if not opts:return False
   if best is None or len(opts)<len(best[1]):best=(i,opts)
   if len(opts)==1:break
  i,opts=best
  for v in opts:
   nxt=assign(yes,no,i,v)
   if nxt and dfs(*nxt):return True
   if aborted:return False
  return False
 def groups_dfs(yes,no,groups,k,used):
  nonlocal nodes,aborted
  nodes+=1
  if nodes>cap:aborted=True;return False
  if not feasible(yes,no):return False
  if k==len(groups):return dfs(yes,no)
  f,G=groups[k];q=len(G)
  avail=(1<<n)-1
  for i in G:avail&=allowed_edge[i]&~no[i]
  avail&=~used.get(f,0)
  thresh=(2,3,4,4)[q-1]
  avail&=sum(1<<i for i in range(n)if r[i]>=thresh)
  required=0
  for i in G:required|=yes[i]
  if required&~avail:return False
  free=avail&~required;sub=free
  while True:
   target=required|sub
   kdeg=target.bit_count()
   if kdeg<=4 and(q==1 or kdeg==4) and all(tuple((target&m).bit_count()for m in mask)in pats[i]for i in G):
    nxt=(yes,no)
    for i in G:
     nxt=assign(*nxt,i,target)if nxt else None
    if nxt:
     uu=used.copy();uu[f]=uu.get(f,0)|target
     for es in internal(q,target):
      N=force_edges(*nxt,es)
      if N and groups_dfs(*N,groups,k+1,uu):return True
   if aborted:return False
   if sub==0:break
   sub=(sub-1)&free
  return False
 for spec in itertools.product(*parts):
  G=[]
  for f,(block,part) in enumerate(zip(blocks,spec)):
   j=0
   for k in part:G.append((f,block[j:j+k]));j+=k
  # largest equal-neighbor group first
  G.sort(key=lambda a:-len(a[1]))
  if groups_dfs([0]*n,[0]*n,G,0,{}):return True,nodes
  if aborted:return None,nodes
 return False,nodes
if __name__=='__main__':
 D=json.load(open('a49-X5-rank3-odd-parity-verified-rem.json'));out={}
 for S,H in D.items():
  rem=[];stat=collections.Counter()
  for h in H:
   if sum(h[1:4])>9 or h[2]<2:rem.append(h);stat['skip']+=1;continue
   t=time.monotonic();nn=0;status=False
   for P in packings(tuple(h[2:4])):
    r,n=solve(int(S),h,P,cap=5000);nn+=n
    if r is not False:status=r;break
   stat['nodes']+=nn
   if status is False:print('EXCLUDE',S,h[:4],nn,round(time.monotonic()-t,3),flush=True);stat['excluded']+=1
   else:rem.append(h);stat['feasible' if status else 'cap']+=1
  print(S,len(H),'->',len(rem),stat,flush=True);out[S]=rem
  json.dump(out,open('a49-X5-r4-pairing-graph-rem.json','w'))
