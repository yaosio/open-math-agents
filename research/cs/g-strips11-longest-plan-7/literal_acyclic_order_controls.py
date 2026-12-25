"""Independent explicit canonical row enumeration for topological weights,
and BFS geodesic checks of order-only causal caps."""
from itertools import product,permutations
from fractions import Fraction
from collections import defaultdict,deque
from math import prod,factorial
from random import Random
rng=Random(25)
def rowchoices(n,e,prior):
 # Raw canonical rows with one sign per other variable, or unconditional.
 options=[[0]+[1<<(2*j+b)for b in range(2)if 2*j+b in prior]for j in range(n)if j!=e//2]
 a=[sum(x)for x in product(*options)]
 if e^1 in prior:a.append(1<<(e^1))
 return a
def control(n,order):
 rows=[rowchoices(n,e,set(order[:i]))for i,e in enumerate(order)]
 R=prod(map(len,rows));N=2*n
 A=[defaultdict(int)for _ in range(N)];B=[defaultdict(int)for _ in range(N-1)];exact=Fraction(0);chain=Fraction(0);unique=0;graphs=[]
 for g in product(*rows):
  avail=[];prior=0
  for i,e in enumerate(order):
   avail.append(sum((g[j]&~prior)==0 for j in range(i,N)))
   prior|=1<<e
  prob=Fraction(1,prod(avail));exact+=prob
  for i,x in enumerate(avail):A[i][x]+=1
  for i in range(N-1):B[i][avail[i],avail[i+1]]+=1
  runs=[];k=1
  for i in range(1,N):
   if g[i]>>order[i-1]&1:k+=1
   else:runs.append(k);k=1
  runs.append(k)
  chain+=Fraction(prod(factorial(a)for a in runs),factorial(N));unique+=len(runs)==1
  z=[0]*N
  for i,e in enumerate(order):z[e]=g[i]
  graphs.append(tuple(z))
 means=[Fraction(sum(x*w for x,w in a.items()),R)for a in A]
 jensen=R/prod(means)
 singles=[sum((Fraction(w,R*x)for x,w in a.items()),Fraction(0))for a in A]
 pairs=[sum((Fraction(w,R*x*y)for (x,y),w in a.items()),Fraction(0))for a in B]
 dp=[Fraction(0)]*(N+1);dp[0]=R
 for i in range(N):
  dp[i+1]=max(dp[i+1],dp[i]*singles[i])
  if i+1<N:dp[i+2]=max(dp[i+2],dp[i]*pairs[i])
 assert jensen<=R*prod(singles)<=dp[N]<=exact
 # chain bound is a different probability weighting, not pointwise
 # below random-topological-sort weight.
 return exact,chain,unique,graphs
u=set();p=q=Fraction(0);h=0
for o in permutations(range(4)):
 a,b,c,g=control(2,o);u.update(g);p+=a;q+=b;h+=c
assert p==len(u) and h<=q<=p
print('n2 full exact order probability mass',p,'unique graph count',len(u),'chain lower',q,'unique-order',h,flush=True)
for i in range(60):
 o=list(range(6));rng.shuffle(o);control(3,o)
print('60 independent n3 explicit graph controls PASS',flush=True)
# BFS controls on random n7 DAGs; for every shortest path that uses all
# variables, calculate independent order-only capacity based on final literals.
n=7;N=128;checked=0;allused=0
for i in range(300):
 o=list(range(14));rng.shuffle(o);pos={p:j for j,p in enumerate(o)}
 raw={e:rng.choice(rowchoices(n,e,set(o[:j])))for j,e in enumerate(o)}
 # canonical enabling rule as a literal disjunction
 adj=[[]for _ in range(N)]
 for x in range(N):
  true=sum(1<<(2*j+(x>>j&1))for j in range(n))
  for j in range(n):
   e=2*j+1-(x>>j&1)
   if raw[e]&true:adj[x].append(x^(1<<j))
 for s in rng.sample(range(N),5):
  D={s:0};P={s:None};Q=deque([s])
  while Q:
   x=Q.popleft()
   for y in adj[x]:
    if y not in D:D[y]=D[x]+1;P[y]=x;Q.append(y)
  for t in D:
   if not D[t]:continue
   cur=t;path=[t];used=0;c=[0]*14
   while P[cur]!=None:
    prev=P[cur];v=(cur^prev).bit_length()-1;used|=1<<v;c[pos[2*v+(cur>>v&1)]]+=1;cur=prev;path.append(cur)
   checked+=1
   if used!=127:continue
   allused+=1
   sel=[int((t>>(e//2)&1)==e%2)for e in o]
   assert not sel[0]
   cap=[sum(sel[j:])for j in range(14)];cap[0]=0
   mate=[pos[e^1]for e in o];b=[min(cap[j],cap[mate[j]]+sel[j])for j in range(14)]
   ub=sum(min(b[j]+b[mate[j]],cap[j])if mate[j]==j+1 else b[j]+b[mate[j]] for j in range(14)if j<mate[j])
   assert all(c[j]<=b[j]for j in range(14)) and D[t]<=ub,(o,t,D[t],ub)
print('n7 BFS paths',checked,'all-used',allused,'all order bounds PASS')
