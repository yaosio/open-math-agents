"""Conditional proof game preserving enough locked maxima without knowing
which projected comparison outcome is hard. Group old locked maxima by
equivalence of BOTH induced child problems, with comparison orientation.
Bellman ensures all members of each group stay tight on at least one
common outcome. Treat unknown choices as universally quantified; for
every possible assignment the adversary must have a safe branch.
A failure is only a failure of this conservative abstraction.
"""
import collections,time,sys,json
from itertools import combinations,product
from projection_bound import add,below,bits
from forward_lower import same
from locked_pool import projected,update,block_sig,block_iso

memo=collections.defaultdict(list);nodes=0;hits=0;maxnodes=15000;stop=False;deadline=0
counter=collections.Counter();failure=None;directFailures=[];useclosure="--closure" in sys.argv
def strength(P,L):
 if not useclosure:return 2*L.bit_count()
 mask=0
 for i in bits(L):mask|=(1<<(2*i))|P[2*i]
 return mask.bit_count()

def group_choices(A,B,L,LA,LB):
 groups=[]
 for i in bits(L):
  Qa,ka=projected(A,2*i+1);Qb,kb=projected(B,2*i+1)
  for rec in groups:
   mask,R,r,S,s=rec
   if same(Qa,ka,R,r) and same(Qb,kb,S,s):
    rec[0]|=1<<i;break
  else:groups.append([1<<i,Qa,ka,Qb,kb])
 uncertain=[]
 for mask,*_ in groups:
  if LA&mask:LA|=mask
  if LB&mask:LB|=mask
  if not((LA|LB)&mask):uncertain.append(mask)
 # Each group remains tight in at least one outcome; allowing exactly
 # one assignment is conservative (additional tight keys only help).
 for choices in product((0,1),repeat=len(uncertain)):
  a,b=LA,LB
  for mask,side in zip(uncertain,choices):
   if side==0:a|=mask
   else:b|=mask
  yield a,b,[g[0] for g in groups]

def safe(P,L,T,b,h):
 global nodes,hits,stop,failure
 if strength(P,L)<=9:return False
 if h==0:return True
 if stop or nodes>=maxnodes or time.time()>deadline:
  stop=True;return False
 key=(b,h,block_sig(P,L,T)[2])
 for R,M,N,result in memo[key]:
  if block_iso(P,L,T,R,M,N):hits+=1;return result
 nodes+=1
 D=below(P);result=True
 for a,z in combinations(range(16),2):
  if (P[a]|D[a])>>z&1:continue
  if (a%2 and L>>(a//2)&1) or (z%2 and L>>(z//2)&1):
   counter['locked move forbidden']+=1;continue
  TT=T
  for x in [a,z]:
   if x%2:TT&=~(1<<(x//2))
  A=add(P,a,z);B=add(P,z,a)
  (ra,la),(rb,lbm)=update(P,A,B,L,TT,b)
  if ra or rb:counter['one branch refuted']+=1;continue
  for ma,mb,groups in group_choices(A,B,L,la,lbm):
   counter['assignments']+=1
   options=sorted([(ma,A),(mb,B)],key=lambda r:-strength(r[1],r[0]))
   if any(strength(Q,mask)>9 and safe(Q,mask,TT,b-1,h-1) for mask,Q in options):continue
   result=False
   failure={'budget':b,'h':h,'locked':L,'untouched':T,'P':P,'pair':[a,z],'group masks':groups,'branch locks':[ma,mb],'child masks':[A,B]}
   if max(strength(A,ma),strength(B,mb))<=9 and len(directFailures)<10:directFailures.append(failure)
   break
  if not result:break
 memo[key].append((P,L,T,result))
 return result

if __name__=='__main__':
 P=(0,)*16
 for i in range(8):P=add(P,2*i,2*i+1)
 limit=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1]!='--closure' else 6
 t=time.time();deadline=t+100
 for h in range(1,limit+1):
  result=safe(P,255,255,20,h)
  print('horizon',h,'proved',result,'nodes',nodes,'hits',hits,'counts',dict(counter),'seconds',round(time.time()-t,3),'cap',stop,flush=True)
  if not result:
   print('failure abstraction',failure,flush=True)
   print('direct failures',directFailures,flush=True)
   json.dump(failure,open('locked-group-failure.json','w'));break
