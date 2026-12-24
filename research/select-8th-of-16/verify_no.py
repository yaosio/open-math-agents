"""Independent conditional refutation checker for native proof-DAGs.
Each leaf must fail an external known/static/projection lower bound.
Every internal state enumerates ALL incomparable next comparisons; each
must be either excluded by a checked tight cut or have a refuted child.
No use of proof number values, hashes as equality, or search order.
"""
import collections,json,sys,time
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,bits,induced,reduce,static,solved,TABLE
from rank2 import exact_extreme
from disk_oracle import normalize
from forward_lower import same
from fast_projection import cuts
from max_deletion_constraints import lb
from symmetric_prefix_certificate import eligible_extra,cut_data

@lru_cache(maxsize=150000)
def bound(P,k):
 P,k=normalize(P,k);v=exact_extreme(P,k)
 if v is not None:return v
 return lb(P,k)

def direct(P,k,b):
 if b<0:return True
 if static(P,k)>b or bound(P,k)>b:return True
 for D,U,S,k2,c in cuts(P,k,4):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<=b:continue
  Q=induced(P,S)
  if bound(Q,k2)+c>b:return True
 return False

def verify_tight(P,k,b,wanted,M):
 # Verify only requested tight exclusions, finish early when all covered.
 B=below(P);remaining=set(wanted)
 if not remaining:return True
 for D,U,S,k2,c in cuts(P,k,M):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<b:continue
  Q=induced(P,S);v=bound(Q,k2)
  if v+c>b:return True
  if v+c!=b:continue
  X=sum(1<<i for i in bits(D) if not(P[i]&~U));Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
  index={x:i for i,x in enumerate(bits(S))}
  for i,j in list(remaining):
   m=(1<<i)|(1<<j)
   if m&S==m:
    x,y=index[i],index[j]
    no=bound(add(Q,x,y),k2)>v-1 or bound(add(Q,y,x),k2)>v-1
   else:no=eligible_extra(i,j,D,U,S,X,Y)
   if no:remaining.remove((i,j))
  if not remaining:return True
 return not remaining

@lru_cache(maxsize=20000)
def checked_cut(P,k,D,U,c,v):
 S,k2,X,Y,c0,Q=cut_data(P,D,U,k)
 assert c0==c and bound(Q,k2)>=v
 return S,k2,X,Y,Q

def check_terminal(P,k,b,w):
 if w is True:return direct(P,k,b)
 tag,*args=w
 if tag=="budget":return b<0 and not args
 if tag=="known":return bound(P,k)>=args[0]>b
 if tag=="static":return static(P,k)>=args[0]>b
 assert tag=="projection"
 D,U,c,v=args;checked_cut(P,k,D,U,c,v)
 return c+v>b

def check_tight(P,k,b,i,j,w):
 D,U,c,v,kind,dr,h=w
 S,k2,X,Y,Q=checked_cut(P,k,D,U,c,v)
 assert c+v==b
 if kind==1:return eligible_extra(i,j,D,U,S,X,Y)
 assert kind==0 and (1<<i|1<<j)&S==(1<<i|1<<j)
 ix={x:i for i,x in enumerate(bits(S))};x,y=ix[i],ix[j]
 assert dr in (0,1)
 return bound(add(Q,x,y) if dr==0 else add(Q,y,x),k2)>=h>v-1

if __name__=='__main__':
 D=json.load(open(sys.argv[1]));M=int(sys.argv[2]) if len(sys.argv)>2 else 2
 A=D['nodes'];seen=set();counts=collections.Counter();t=time.time()
 def rec(i):
  assert 0<=i<len(A)
  if i in seen:return
  a=A[i];P=tuple(a['P']);k=a['k'];b=a['b'];assert b<0 or not solved(P,k)
  if a.get('terminal'):
   assert check_terminal(P,k,b,a["terminal"]),('terminal not verified',i,P,k,b,static(P,k),bound(P,k))
   counts['direct']+=1
  else:
   B=below(P);pairs=set((x,y) for x,y in combinations(range(len(P)),2) if not((P[x]|B[x])>>y&1))
   rows={(x,y):(d,j,w) for x,y,d,j,*w in a['rejects']}
   assert len(rows)==len(a['rejects']) and set(rows)==pairs,('missing moves',i)
   tight=[p for p,(d,j,w) in rows.items() if d==-1 and not w]
   for (x,y),(d,j,w) in rows.items():
    if d==-1 and w:assert check_tight(P,k,b,x,y,w),(i,x,y,w)
   assert verify_tight(P,k,b,tight,M),('tight not verified',i,len(tight))
   counts['tight moves']+=sum(d==-1 for d,j,w in rows.values())
   for (x,y),(d,j,w) in rows.items():
    if d==-1:assert j==-1;continue
    assert d in (0,1)
    Q,k2=normalize(add(P,x,y) if d==0 else add(P,y,x),k);r=A[j]
    assert r['b']==b-1 and same(Q,k2,tuple(r['P']),r['k'])
    rec(j);counts['child refutations']+=1
  seen.add(i)
  if len(seen)%100==0:print('checked',len(seen),'of',len(A),'sec',round(time.time()-t,1),flush=True)
 roots=D.get('roots',[D['root']]);assert roots and roots[0]==D['root']
 for i in roots:rec(i)
 assert len(seen)==len(A)
 print('VERIFIED conditional refutation',len(A),'nodes',dict(counts),'sec',round(time.time()-t,2),flush=True)
