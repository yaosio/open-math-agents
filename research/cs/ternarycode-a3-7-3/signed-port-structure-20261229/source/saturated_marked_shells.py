"""Helper exact marked-coordinate shell isometry catalogue and degree caps."""
from itertools import combinations,permutations,product
from collections import Counter
V=range(6);E=list(combinations(V,2));R=[tuple(r) for r in combinations(E,6) if all(sum(v in e for e in r)==2 for v in V)]
G=list(permutations(V));reps=[((0,1),(0,5),(1,2),(2,3),(3,4),(4,5)),((0,1),(0,2),(1,2),(3,4),(3,5),(4,5))];norm={}
for r in R:
 norm[r]=[(reps.index(q),p) for p in G if (q:=tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in r))) in reps]
def canonical(W,swap=True):
 ans=None
 for sw in ((0,1) if swap else (0,)):
  r=tuple(sorted((i,j) for c,i,j,s,t in W if c==sw))
  for typ,p in norm[r]:
   Z=[]
   for c,i,j,s,t in W:
    a,b=p[i],p[j]
    if a>b:a,b,s,t=b,a,t,s
    Z.append((c^sw,a,b,s,t))
   flips=[]
   for v in V:
    x=[]
    for c,i,j,s,t in Z:
     if c!=0:continue
     if i==v:x.append((j,s))
     if j==v:x.append((i,t))
    flips.append(min(x)[1])
   q=(typ,tuple(sorted((c,i,j,s^flips[i],t^flips[j]) for c,i,j,s,t in Z)))
   if ans is None or q<ans:ans=q
 return ans
def nbr(Q,v):return sorted(w for e in Q for w in e if v in e and w!=v)
def word(W):
 C=[]
 for c,i,j,s,t in W:
  w=[0]*7;w[0]=c+1;w[i+1]=s+1;w[j+1]=t+1;C.append(w)
 return C
def distance(x,y):return sum(a!=b for a,b in zip(x,y))
def generate(m):
 B=[tuple(b) for b in combinations(E,m-6) if all(sum(v in e for e in b)<=2 for v in V)]
 seen=set();hist=Counter()
 for r in reps:
  for b in B:
   rn=[nbr(r,v) for v in V];bn=[nbr(b,v) for v in V];opts=[]
   for v in V:
    f={1^rn[v].index(w)^bn[v].index(w) for w in set(rn[v])&set(bn[v])}
    if len(f)>1:opts.append([])
    elif f:opts.append(list(f))
    elif bn[v]:opts.append([0,1])
    else:opts.append([0])
   for bits in product(*opts):
    W=[]
    for c,Q,n in [(0,r,rn),(1,b,bn)]:
     for i,j in Q:W.append((c,i,j,n[i].index(j)^(bits[i] if c else 0),n[j].index(i)^(bits[j] if c else 0)))
    C=word(W);assert all(distance(x,y)>=3 for x,y in combinations(C,2))
    z=canonical(W,m==12);seen.add(z);hist[len(W)-len({(i,j) for c,i,j,s,t in W})]+=1
 print(m,'raw',sum(hist.values()),'classes',len(seen),'full triples',dict(Counter(len(W)-len({(i,j) for c,i,j,s,t in W}) for _,W in seen)),flush=True)
 return seen
M=generate(12);assert len(M)==59
N=generate(11);assert len(N)==617
allE=[(i,j) for i,j in combinations(range(12),2) if i//2!=j//2];ei={e:i for i,e in enumerate(allE)};allmask=(1<<60)-1
Ts=[]
for p in combinations(range(12),3):
 if len({i//2 for i in p})<3:continue
 m=sum(1<<ei[e] for e in combinations(p,2));w=[0]*6
 for x in p:w[x//2]=x%2+1
 Ts.append((m,w))
hist=Counter()
for typ,W in sorted(M):
 marked=sum(1<<ei[(2*i+s,2*j+t)] for c,i,j,s,t in W);assert marked.bit_count()==12;avail=allmask^marked
 T=[(m,w) for m,w in Ts if m&avail==m];n=len(T);inc=[0]*60;adj=[0]*n
 for i,(m,w) in enumerate(T):
  q=m
  while q:
   b=q&-q;q^=b;inc[b.bit_length()-1]|=1<<i
  adj[i]=sum(1<<j for j,(r,z) in enumerate(T) if distance(w,z)>=3)
 def has(P,R):
  if not R:return True
  q=R;bestc=n+1;B=0
  while q:
   b=q&-q;q^=b;z=P&inc[b.bit_length()-1];c=z.bit_count()
   if c<bestc:bestc=c;B=z
   if c<2:break
  while B:
   t=B&-B;B^=t;i=t.bit_length()-1;m=T[i][0]
   if m&R==m and has(P&adj[i],R^m):return True
  return False
 status=26
 if has((1<<n)-1,avail):status=28
 else:
  for m,w in T:
   P=sum(1<<j for j,(r,z) in enumerate(T) if not(r&m))
   if has(P,avail^m):status=27;break
 full=len(W)-len({(i,j) for c,i,j,s,t in W});hist[full,status]+=1
print('m12 degree cap',dict(hist),flush=True)
assert sum(v for (t,s),v in hist.items() if s==28)==45
assert sum(v for (t,s),v in hist.items() if s==27)==6
assert sum(v for (t,s),v in hist.items() if s==26)==8
