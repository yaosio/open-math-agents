"""Test protected-max adversary after 8 disjoint pairs.
A tight projected median15 lower bound locks a previously compared max
against another comparison. Keep only original upper keys never
recompared, so each still has its unique original partner.
For each candidate algorithm move, choose an adversarial branch with
most remaining certified locks. Inheritance is rigorous via symmetric
projected outcomes or a certified easy opposite branch. A failed
five-lock invariant is not a counterexample to V8(16)>=29.
"""
import json,collections,time,os
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,induced,bits
from disk_oracle import normalize
from max_deletion_constraints import lb
from forward_lower import same
from backward_contracts import U

U0=U()
for P,k,v,src in json.load(open(os.environ.get('LOCK_UPPER','combined-upper.json'))):U0.insert(tuple(P),k,v,src)

@lru_cache(maxsize=150000)
def upper(P,k):return U0.get(P,k)[0]

@lru_cache(maxsize=100000)
def projected(P,x):
 return normalize(induced(P,65535^(1<<x)),8)

def block_sig(P,L,T):
 B=below(P)
 # Per-block role-invariant degree/lock/untouched signatures.
 sig=[(bool(L>>i&1),bool(T>>i&1),P[2*i].bit_count(),B[2*i].bit_count(),P[2*i+1].bit_count(),B[2*i+1].bit_count()) for i in range(8)]
 def label(s):
  d={x:j for j,x in enumerate(sorted(set(s)))}
  return tuple(d[x] for x in s)
 c=label(sig)
 def rel(i,j):
  return sum(1<<(2*a+b) for a in (0,1) for b in(0,1) if P[2*i+a]>>(2*j+b)&1)
 for _ in range(3):
  c=label([(c[i],tuple(sorted((c[j],rel(i,j),rel(j,i)) for j in range(8)))) for i in range(8)])
 invariant=tuple(sorted((sig[i],c[i],tuple(sorted((c[j],rel(i,j),rel(j,i)) for j in range(8)))) for i in range(8)))
 return c,sig,invariant

def block_iso(A,L,T,B,M,N):
 c,sig,k=block_sig(A,L,T);d,ssig,h=block_sig(B,M,N)
 if k!=h:return False
 cand=[[j for j in range(8) if c[i]==d[j] and sig[i]==ssig[j]] for i in range(8)]
 order=sorted(range(8),key=lambda i:len(cand[i]));m={}
 def rec(s,used):
  if s==8:return True
  i=order[s]
  for j in cand[i]:
   if used>>j&1:continue
   ok=True
   for x,y in m.items():
    for r in (0,1):
     for q in (0,1):
      if bool(A[2*i+r]>>(2*x+q)&1)!=bool(B[2*j+r]>>(2*y+q)&1) or bool(A[2*x+q]>>(2*i+r)&1)!=bool(B[2*y+q]>>(2*j+r)&1):ok=False;break
     if not ok:break
    if not ok:break
   if ok:
    m[i]=j
    if rec(s+1,used|1<<j):return True
    del m[i]
  return False
 return rec(0,0)

def update(P,A,B,L,T,b):
 # return (refuted, new lock mask) per branch
 LA=LB=0;badA=badB=False
 for i in bits(T):
  x=2*i+1;Q,k=projected(A,x);R,j=projected(B,x)
  va=lb(Q,k);vb=lb(R,j)
  if va>b-1:badA=True
  if vb>b-1:badB=True
  if va==b-1:LA|=1<<i
  if vb==b-1:LB|=1<<i
  if L>>i&1:
   if same(Q,k,R,j):LA|=1<<i;LB|=1<<i
   else:
    ua=upper(Q,k);ub=upper(R,j)
    if ua is not None and ua<b-1:LB|=1<<i
    if ub is not None and ub<b-1:LA|=1<<i
 return (badA,LA),(badB,LB)

def run(depth=5,limit=10000):
 P=(0,)*16
 for i in range(8):P=add(P,2*i,2*i+1)
 frontier=[(P,255,255,[])]
 t=time.time();cnt=collections.Counter()
 for s in range(depth):
  b=20-s;nxt=collections.defaultdict(list);minlock=8;failed=[]
  for P,L,T,path in frontier:
   D=below(P)
   for a,z in combinations(range(16),2):
    if (P[a]|D[a])>>z&1:continue
    # Moving a locked maximum has a proven losing outcome.
    if (a%2 and L>>(a//2)&1) or (z%2 and L>>(z//2)&1):
     cnt['forbidden locked moves']+=1;continue
    TT=T
    for x in (a,z):
     if x%2:TT&=~(1<<(x//2))
    A=add(P,a,z);B=add(P,z,a)
    (ra,la),(rb,lbm)=update(P,A,B,L,TT,b)
    if ra or rb:cnt['refuted move']+=1;continue
    # Pick a branch that maximally preserves locks; opposite branch
    # need not be visited because we are testing an adversarial strategy.
    if lbm.bit_count()>la.bit_count():A,B=B,A;la,lbm=lbm,la;a0,z0=z,a
    else:a0,z0=a,z
    pp=path+[(a0,z0,la)]
    minlock=min(minlock,la.bit_count())
    if la.bit_count()<5:
     failed.append((pp,la,lbm));continue
    sig=block_sig(A,la,TT)[2]
    if any(block_iso(A,la,TT,R,M,N) for R,M,N,_ in nxt[sig]):continue
    nxt[sig].append((A,la,TT,pp))
   if sum(map(len,nxt.values()))>limit:break
  print('depth',s+1,'minimum locks of best branch',minlock,'new states',sum(map(len,nxt.values())),'failed moves',len(failed),'counts',dict(cnt),'sec',round(time.time()-t,2),flush=True)
  if failed:
   print('FIRST invariant failure (not full problem counterexample)',failed[0],flush=True);return
  frontier=[r for v in nxt.values() for r in v]
  if not frontier:print('all adversarial branches refuted',flush=True);return
  if len(frontier)>limit:print('state cap',flush=True);return
if __name__=='__main__':run()
