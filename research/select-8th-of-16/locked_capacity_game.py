"""Generalized locked-maximum capacity game, not limited to original
untouched partners. At any state every locked maximum must eventually
be certified above the selected rank via at least one of its current
cover predecessors, because future comparisons touching it are forbidden.
Minimize union of those predecessors' upward cones. If even the
minimum contains >9 keys, a terminal median-of-16 is impossible.
"""
import collections,time,sys,json
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,bits,solved
from forward_lower import same
from locked_pool import projected,upper,lb,block_sig,block_iso
from locked_group_game import group_choices
from sym_completion import embed
from fast_projection import guard

@lru_cache(maxsize=100000)
def capacity(P,L):
 B=below(P);options=[]
 xmask=sum(1<<(2*i+1) for i in bits(L))
 for i in bits(L):
  x=2*i+1
  assert P[x]==0
  opts=[]
  for p in bits(B[x]):
   if P[p]&B[x]:continue
   opts.append((1<<p)|P[p])
  assert opts
  opts=set(opts)
  opts=[o for o in opts if not any(q!=o and q&o==q for q in opts)]
  options.append(opts)
 options.sort(key=len);best=17
 def rec(i,S):
  nonlocal best
  if S.bit_count()>=best:return
  if i==len(options):best=S.bit_count();return
  for s in options[i]:rec(i+1,S|s)
 rec(0,xmask)
 return best

extraRows=[]
try:
 for Q,k,v,w in json.load(open('lock-extra-lower.json')):extraRows.append((tuple(Q),k,v,w))
except FileNotFoundError:pass
useproject="--project" in sys.argv or "--project3" in sys.argv
@lru_cache(maxsize=100000)
def at_least(Q,k,b):
 if lb(Q,k)>=b:return True
 for R,j,v,w in extraRows:
  if v>=b and same(Q,k,R,j):return True
 if not useproject:return False
 return guard(Q,k,b-1,3 if "--project3" in sys.argv else 2,True)[0]

def update(P,A,B,L,b):
 LA=LB=0;badA=badB=False
 for i in range(8):
  x=2*i+1
  if A[x] and B[x]:continue
  Qa,ka=projected(A,x);Qb,kb=projected(B,x)
  va=lb(Qa,ka) if not A[x] else -1
  vb=lb(Qb,kb) if not B[x] else -1
  if not A[x] and at_least(Qa,ka,b):badA=True
  if not B[x] and at_least(Qb,kb,b):badB=True
  if not A[x] and at_least(Qa,ka,b-1):LA|=1<<i
  if not B[x] and at_least(Qb,kb,b-1):LB|=1<<i
  if L>>i&1:
   assert not A[x] and not B[x]
   if same(Qa,ka,Qb,kb):LA|=1<<i;LB|=1<<i
   else:
    ua=upper(Qa,ka);ub=upper(Qb,kb)
    if ua is not None and ua<b-1:LB|=1<<i
    if ub is not None and ub<b-1:LA|=1<<i
 return (badA,LA),(badB,LB)

@lru_cache(maxsize=80000)
def weaker(Q,k,R,j):
 # Q constraints embed into R, so hardness of R implies hardness of Q.
 if len(Q)!=len(R) or k!=j:return False
 if sum(x.bit_count() for x in Q)>sum(x.bit_count() for x in R):return False
 if same(Q,k,R,j):return True
 if embed(Q,R) is not None:return True
 return k==len(Q)+1-k and embed(Q,below(R)) is not None

@lru_cache(maxsize=30000)
def implication(A,B):
 rows=[]
 for side,P in enumerate((A,B)):
  for i in range(8):
   if not P[2*i+1]:
    Q,k=projected(P,2*i+1);rows.append((side*8+i,Q,k))
 imp=[0]*16
 for x,Q,k in rows:
  for y,R,j in rows:
   if x!=y and weaker(R,j,Q,k):imp[x]|=1<<y
 # Transitive closure of implications.
 for z in range(16):
  for x in range(16):
   if imp[x]>>z&1:imp[x]|=imp[z]
 return tuple(imp)

def dom_closure(A,B,ma,mb):
 imp=implication(A,B);mask=ma|(mb<<8)
 for x in bits(mask):mask|=imp[x]
 return mask&255,mask>>8

memo=collections.defaultdict(list);nodes=hits=0;stop=False;deadline=0;counts=collections.Counter();direct=[];usedom='--dom' in sys.argv;useglobal='--global' in sys.argv;usedips='--dips' in sys.argv
@lru_cache(maxsize=100000)
def globally_refuted(P,b):
 return guard(P,8,b,2,True)[0]
def safe(P,L,b,h):
 global nodes,hits,stop
 if useglobal and globally_refuted(P,b):return True
 cap=capacity(P,L)
 if solved(P,8):return False
 if h==0:return cap>9
 if cap<=9 and not usedips:return False
 if stop or nodes>=20000 or time.time()>deadline:stop=True;return False
 key=(b,h,block_sig(P,L,255)[2])
 for R,M,v in memo[key]:
  if block_iso(P,L,255,R,M,255):hits+=1;return v
 nodes+=1;D=below(P);result=True
 for a,z in combinations(range(16),2):
  if (P[a]|D[a])>>z&1:continue
  if (a%2 and L>>(a//2)&1) or (z%2 and L>>(z//2)&1):
   counts['locked move forbidden']+=1;continue
  A=add(P,a,z);B=add(P,z,a)
  (ra,la),(rb,lbm)=update(P,A,B,L,b)
  if ra or rb:counts['refuted move']+=1;continue
  for ma,mb,groups in group_choices(A,B,L,la,lbm):
   counts['assignment']+=1
   if usedom:
    ma0,mb0=ma,mb;ma,mb=dom_closure(A,B,ma,mb)
    counts['dominance new locks']+=(ma^ma0).bit_count()+(mb^mb0).bit_count()
   options=sorted([(ma,A),(mb,B)],key=lambda r:-capacity(r[1],r[0]))
   if any(safe(Q,mask,b-1,h-1) for mask,Q in options):continue
   result=False
   if max(capacity(A,ma),capacity(B,mb))<=9 and len(direct)<10:
    direct.append({'P':P,'budget':b,'locked':L,'pair':[a,z],'groups':groups,'children locks':[ma,mb],'capacities':[capacity(A,ma),capacity(B,mb)],'children':[A,B]})
   break
  if not result:break
 memo[key].append((P,L,result))
 return result

if __name__=='__main__':
 p=(0,)*16
 for i in range(8):p=add(p,2*i,2*i+1)
 t=time.time();deadline=t+100;limit=int(sys.argv[1]) if len(sys.argv)>1 else 8
 for h in range(1,limit+1):
  v=safe(p,255,20,h)
  print('horizon',h,'proved',v,'nodes',nodes,'hits',hits,'counts',dict(counts),'seconds',round(time.time()-t,3),'cap',stop,flush=True)
  if not v:
   print('direct abstraction failures',direct,flush=True);break
