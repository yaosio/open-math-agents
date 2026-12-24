"""Check adversarial prefix/suffix projection bounds against published exact corpus.
Uses an invariant bucket and explicit isomorphism check, never trusts a hash as equality.
"""
import lzma,collections,random,time,json
from functools import lru_cache
from projection_bound import bits,below,induced,reduce,static,simple_lower,solved
def dual(P):return below(P)
def normalize(P,k):
 P,k=reduce(P,k)
 if k>len(P)+1-k:P,k=dual(P),len(P)+1-k
 return P,k
def colors(P):
 B=below(P);n=len(P)
 sig=[(P[x].bit_count(),B[x].bit_count()) for x in range(n)]
 def label(s):
  d={h:i for i,h in enumerate(sorted(set(s)))}
  return tuple(d[h] for h in s)
 c=label(sig)
 for _ in range(n):
  s=[(c[x],tuple(sorted(c[y] for y in bits(P[x]))),tuple(sorted(c[y] for y in bits(B[x])))) for x in range(n)]
  c2=label(s)
  if c2==c:break
  c=c2
 # Preserve actual degree/neighborhood signatures, not just rank labels.
 sig=tuple(sorted((c[x],P[x].bit_count(),B[x].bit_count(),tuple(sorted(c[y] for y in bits(P[x]))),tuple(sorted(c[y] for y in bits(B[x])))) for x in range(n)))
 return c,sig
def key(P,k):
 c,s=colors(P)
 return len(P),k,s
def iso(P,Q):
 if P==Q:return True
 c,s=colors(P);d,t=colors(Q)
 if s!=t:return False
 n=len(P);cand=[[j for j in range(n) if d[j]==c[i]] for i in range(n)]
 order=sorted(range(n),key=lambda i:(len(cand[i]),-((P[i]|below(P)[i]).bit_count())))
 M={}
 def rec(k,used):
  if k==n:return True
  i=order[k]
  for j in cand[i]:
   if used>>j&1:continue
   if any(bool(P[i]>>x&1)!=bool(Q[j]>>y&1) or bool(P[x]>>i&1)!=bool(Q[y]>>j&1) for x,y in M.items()):continue
   M[i]=j
   if rec(k+1,used|1<<j):return True
   del M[i]
  return False
 return rec(0,0)
T=collections.defaultdict(list)
rng=random.Random(162657)
SAMPLE=collections.defaultdict(list);seen=collections.Counter()
with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
 for line in f:
  n,k,v,ss,*_=line.rstrip().split('\t');n,k,v=map(int,(n,k,v));P=tuple(int(s,16) for s in ss.split(','))
  if n<=9:
   T[key(P,k)].append((P,v))
   if k==n+1-k:T[key(dual(P),k)].append((dual(P),v))
  if n<8:continue
  seen[n]+=1
  if len(SAMPLE[n])<120:SAMPLE[n].append((P,k,v))
  else:
   j=rng.randrange(seen[n])
   if j<120:SAMPLE[n][j]=(P,k,v)
print('loaded',sum(len(v) for v in T.values()),'table entries; samples', {n:len(v) for n,v in SAMPLE.items()},flush=True)
@lru_cache(maxsize=200000)
def lookup(P,k):
 P,k=normalize(P,k)
 if solved(P,k):return 0
 for Q,v in T.get(key(P,k),()):
  if iso(P,Q):return v
 return None
def augmented(P,k,M=3):
 n=len(P);full=(1<<n)-1;B=below(P);best=simple_lower(P,k);witness=None
 # Only cuts with |D|+|U| <= M. Formulate each as assignment of a
 # chosen deleted set. For truly unknown retained states, fall back
 # to static/matching bound; avoid deeper search inside this test.
 from itertools import combinations
 for m in range(1,min(M,n-1)+1):
  for rem in combinations(range(n),m):
   mask=sum(1<<x for x in rem);S=full^mask
   for part in range(1<<m):
    D=sum(1<<x for j,x in enumerate(rem) if part>>j&1);U=mask^D
    k2=k-D.bit_count()
    if not 1<=k2<=S.bit_count():continue
    if any(B[x]&~D for x in bits(D)) or any(P[x]&~U for x in bits(U)):continue
    cost=sum(not(P[x]&(D|S)) for x in bits(D))+sum(not(B[x]&(S|U)) for x in bits(U))
    Q=induced(P,S);found=lookup(Q,k2)
    if found is None:
     # Matching lower bound cheap; avoid thousands of downset counts here.
     from projection_bound import matching_cost,TABLE
     mcost=matching_cost(Q)
     if mcost is None:continue
     found=TABLE[len(Q)][min(k2,len(Q)+1-k2)-1]-mcost
    if found+cost>best:best=found+cost;witness=(D,U,Q,k2,cost,found)
 return best,witness
examples=[];stats=collections.defaultdict(collections.Counter)
for n,A in sorted(SAMPLE.items()):
 for P,k,v in A:
  b=static(P,k);s=simple_lower(P,k);h,w=augmented(P,k)
  assert b<=v and s<=v and h<=v,(P,k,v,b,s,h,w)
  c=stats[n];c['n']+=1;c['static_exact']+=b==v;c['simple_exact']+=s==v;c['projection_exact']+=h==v;c['projection_improved_over_simple']+=h>s;c['projection_improved_over_static']+=h>b
  if h>s and len(examples)<20:examples.append({'P':P,'k':k,'exact':v,'static':b,'simple':s,'projection':h,'witness':w})
 print(n,dict(stats[n]),flush=True)
print('examples',json.dumps(examples),flush=True)
