"""Independent representative-level terminal certificate verification.
Does not use builder's graph, anchor assignment, or parent claims.
The all-order private-helper sorting/assembly lemmas (README)
then extend this finite seed to a balanced order-N de Bruijn word.
"""
import os,sys,json,gzip,time
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
# Set the exact promoted helper scope from the certificate; caller cannot
# silently choose a different exceptional catalogue.
file=sys.argv[1] if len(sys.argv)>1 else 'terminal-seed-12.json.gz'
with gzip.open(file,'rt')as f:data=json.load(f)
N=data['N'];os.environ['DB_EXTRA_BLOCK_SUFFIX']=data['promotion']
from roots_global import go,patterns,prev
P=5**(N-1);L=P*5
@lru_cache(maxsize=1000000)
def decode(x):
 assert 0<=x<L,x
 w=[0]*N
 for i in range(N-1,-1,-1):x,w[i]=divmod(x,5)
 return tuple(w)
def F(x):return (x%P)*5+(x//P+1)%5
def encode(w):
 z=0
 for a in w:z=z*5+a
 return z
def necklace(w):
 d=((w[-1]-w[0]-1)%5,)+tuple((a-b)%5 for a,b in zip(w,w[1:]))
 return min(d[i:]+d[:i]for i in range(N))
@lru_cache(maxsize=1000000)
def keycode(x):return necklace(decode(x))
def rep(d):
 w=[0]
 for a in d[1:]:w.append((w[-1]-a)%5)
 assert (w[-1]-w[0]-1)%5==d[0]
 return tuple(w)
def free(w):
 S=set(w)
 for a in set(range(5))-S:
  if not any(w[i]==(a-1)%5 and (a+1)%5 in w[i+1:]for i in range(N)):
   return False
 return True
def gap(z):
 if z==(1,1,1,1,1):return 0
 if sorted(z)==[0,1,1,1,2]:return (z.index(0)-z.index(2))%5
 return None
def safe(w,z):
 assert len(z)==5 and min(z)>=0 and sum(z)==5
 H=[w.count(a)for a in range(5)];hmax=0;lo=N;hi=0
 for a in w:
  hmax=max(hmax,max(H));Q=[H[b]+H[(b+1)%5]for b in range(5)];lo=min(lo,min(Q));hi=max(hi,max(Q))
  H[a]-=1;H[(a+1)%5]+=1
 return hmax+max(z)<=N and all(lo+z[a]+z[(a+1)%5]>=2 and hi+z[a]+z[(a+1)%5]<=N+2 for a in range(5))
def rare_gaps(d):
 # Independent inverse: scan phase histogram, only unique heads;
 # try every translation and integer interval. Verify actual
 # extreme order then normalized source condition.
 w=rep(d);H=[w.count(a)for a in range(5)];out=set()
 for r,a in enumerate(w):
  if H[a]==1:
   for q in range(5):
    b=(a+q)%5;T=[H[(x-q)%5]-(x==b)for x in range(5)]
    for I in (-1,0):
     lift={x%5:x for x in range(I,I+4)}
     if any(T[x]and x not in lift for x in range(5)):continue
     A=N-sum(T[x]*v for x,v in lift.items())
     if A not in range(I,I+4)or A%5==b:continue
     u=w[r:]+tuple((c+1)%5 for c in w[:r]);tail=tuple(lift[(c+q)%5]for c in u[1:]);V=(A,)+tail
     assert sum(V)==N
     if I in V and I+3 in V and V.index(I+3)<N-1-V[::-1].index(I):continue
     f=tuple(x%5 for x in V)
     assert not free(f)
     out.add((b-A)%5)
  H[a]-=1;H[(a+1)%5]+=1
 return out
def run():
 st=time.monotonic();core=data['core'];Z={int(s):tuple(z)for s,z in core['buffers'].items()};pn={int(s):int(t)for s,t in core['next'].items()}
 assert set(Z)==set(pn)==set(pn.values())
 assert {F(s)for s in Z}==set(Z)
 # Independent core successor cycles.
 part={};cycles=0
 for s,z in Z.items():
  w=decode(s);H=[w.count(a)+z[a]for a in range(5)]
  assert min(z)>=0 and sum(z)==5 and max(H)<=N and all(2<=H[a]+H[(a+1)%5]<=N+2 for a in range(5))
  t=pn[s];assert s%P==t//5
  zz=list(z);zz[(w[0]+1)%5]+=1;zz[t%5]-=1;assert tuple(zz)==Z[t]
  if s not in part:
   u=s
   while u not in part:part[u]=cycles;u=pn[u]
   assert u==s;cycles+=1
 assert len(core['cycles'])==cycles
 corekeys=defaultdict(set)
 for s,z in Z.items():corekeys[keycode(s)].add(z)
 O={};zord={};wrep={};ordid={}
 for r,z in data['ordinary']:
  z=tuple(z);w=decode(r);k=keycode(r)
  assert k not in O and k not in corekeys
  assert safe(w,z),(r,z)
  idx=len(O)+cycles;O[k]=r;zord[k]=z;wrep[k]=w;ordid[k]=idx
 print('core',cycles,'cycles',len(corekeys),'default orbits','ordinary',len(O),'independent safety passed',round(time.monotonic()-st,3),flush=True)
 # Every contact checked against actual state/cycle and buffers.
 parent=list(range(cycles+len(O)))
 def root(i):
  while parent[i]!=i:parent[i]=parent[parent[i]];i=parent[i]
  return i
 def where(s):
  if s in Z:return part[s],Z[s]
  k=keycode(s);return ordid[k],zord[k]
 for s,t in data['links']:
  assert s!=t and s%P==t%P,(s,t)
  i,z=where(s);j,zz=where(t)
  y=list(z);y[(s//P+1)%5]+=1;y[(t//P+1)%5]-=1
  assert tuple(y)==zz,(s,t,z,zz)
  i,j=root(i),root(j)
  if i!=j:parent[j]=i
 assert len({root(i)for i in range(len(parent))})==1
 print('all',len(data['links']),'actual same-tail links checked; whole parts connected',round(time.monotonic()-st,3),flush=True)
 # All exceptional roots and all compatible-root obligations, reconstructed.
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 bad,RK,exc,R=go(N,pa,pb)
 allkeys=set(O)|set(corekeys)
 assert RK|exc<=allkeys
 # Every finite root record has the required constant star gap.
 for h in R:
  k=necklace(h);assert k in O and gap(zord[k])==(sum(h)-N)%5
 # Independent oracle checks all colored free orbits, including
 # path halo extras, and rejects canonical-color interference.
 private=0;ambiguous=0;nonflex=[]
 for k in allkeys:
  w=wrep.get(k,rep(k))
  if not free(w):continue
  if k in O:zset={zord[k]}
  else:zset=corekeys[k]
  g=gap(next(iter(zset)))if len(zset)==1 else None
  if g is None:nonflex.append(k)
  if k in bad:continue
  gs=rare_gaps(k)
  if gs:
   assert len(gs)==1,(k,gs)
   assert g==next(iter(gs)),('reserved color conflict',k,g,gs)
   private+=1
 # Complete boundary for every nonflexible free orbit.
 B=set()
 for k in nonflex:
  w=rep(k)
  for i,a in enumerate(w):
   for b in range(5):
    if b==a:continue
    u=w[:i]+(b,)+w[i+1:]
    if free(u):B.add(necklace(u))
 assert B<=allkeys,('uncovered boundary',len(B-allkeys))
 print('root obligations',len(RK),'exceptional forced',len(exc),'reserved colors consistent',private,'nonflex free',len(nonflex),'boundary complete',len(B),'sec',round(time.monotonic()-st,3),flush=True)
 # Optional wholly independent direct forced-source census on N<=12.
 # Each ternary representative produces a candidate forced orbit.
 if N<=12:
  t=time.monotonic();forced=set();assigned=set();nohead=set();coll=defaultdict(set);seen=set()
  for w in product(range(3),repeat=N):
   r=(-sum(w))%N;s=w[r:]+tuple(x+1 for x in w[:r]);m=sum(s)//N;v=tuple((x+1-m)%5 for x in s)
   if v in seen:continue
   seen.add(v);k=necklace(v);forced.add(k)
   if k in allkeys:continue
   B0=[b for b in set(range(5))-set(v[1:])if free((b,)+v[1:])]
   if not B0:nohead.add(k);continue
   for b in B0:
    h=(b,)+v[1:];hk=necklace(h);g=(b-v[0])%5
    if hk not in bad:assigned.add(k)
  assert forced<=allkeys|assigned,('missing forced direct census',len(forced-allkeys-assigned))
  print('independent ternary representative census',len(forced),'forced orbits; all already covered or compatible rare helper',len(assigned),'sec',round(time.monotonic()-t,3),flush=True)
 print('VERIFIED TERMINAL SEED',N,'ordinary orbits',len(O),'core orbits',len(corekeys),'seconds',round(time.monotonic()-st,3),flush=True)
if __name__=='__main__':run()
