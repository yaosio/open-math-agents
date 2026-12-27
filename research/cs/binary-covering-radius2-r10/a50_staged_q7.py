"""Constructive staged binary lift: 50 point bits, exact pair bucket splitting and Walsh cap."""
import sys,time,json,collections,random
sys.path.insert(0,'/tmp/a49-pysat')
from pysat.solvers import Solver
from pysat.formula import IDPool
core=[0,1,2,4,8,15]
def xor_clause(s,a,b,z):
 for c in ([-a,-b,-z],[a,b,-z],[-a,b,z],[a,-b,z]):s.add_clause(c)
def solve_stage(P,k,maxmodels,stats):
 n=50;dim=6+k;remaining=10-dim;need=1<<(remaining-1)
 pool=IDPool(start_from=51);B=[i+1 for i in range(n)];buckets=collections.defaultdict(list)
 with Solver(name='gluecard4')as s:
  def atmost(L,b):
   if b<0:s.add_clause([])
   elif b<len(L):s.add_atmost(L,b)
  def atleast(L,b):atmost([-x for x in L],len(L)-b)
  for i in range(n):
   for j in range(i):
    z=pool.id();xor_clause(s,i+1,j+1,z);buckets[P[i]^P[j]].append(z)
  for d in range(1<<dim):
   l=buckets[d]
   atleast(l,need if d or k<3 else max(need,len(l)))
   atmost(l,len(l)-need+(d==0))
  # Walsh cap18 on characters containing the new bit.
  for u in range(1<<dim):
   l=[-B[i]if (u&P[i]).bit_count()%2 else B[i]for i in range(n)]
   atleast(l,16);atmost(l,34)
  for i,v in enumerate(core):s.add_clause([B[i] if v>>k&1 else -B[i]])
  # A shear depending only on the original quotient labels normalizes one
  # point in each of six independent quotient fibres.
  span={0};gauge=set()
  for i in range(6,n):
   x=P[i]&63
   if x not in span:
    gauge.add(i);span|={y^x for y in span}
  assert len(span)==64
  for i in gauge:s.add_clause([-B[i]])
  # Identical noncore partial points can be permuted; keep bits sorted.
  G=collections.defaultdict(list)
  for i in range(6,n):G[P[i]].append(i)
  for L in G.values():
   L.sort(key=lambda x:(x not in gauge,x))
   for a,b in zip(L,L[1:]):s.add_clause([-B[a],B[b]])
  for it in range(maxmodels):
   s.conf_budget(15000);ok=s.solve_limited();stats[k]['calls']+=1
   if ok is False:return
   if ok is None:stats[k]['conflict_cap']+=1;return
   model=set(s.get_model());bits=[int(v in model)for v in B]
   Q=[v|(x<<dim)for v,x in zip(P,bits)];stats[k]['models']+=1
   yield Q
   s.add_clause([-v if x else v for v,x in zip(B,bits)])
  stats[k]['model_cap']+=1
def cover(P):
 return len(set(P))==50 and len({0}|{a^b for i,a in enumerate(P)for b in P[:i]})==1024
def search(S,N,limits=(32,24,16,4)):
 P=[0]*6+list(S)+[32+x for x,n in enumerate(N)for _ in range(n)]
 assert len(P)==50
 stats=[collections.Counter()for _ in range(4)]
 def dfs(P,k):
  if k==4:return P if cover(P) else None
  for Q in solve_stage(P,k,limits[k],stats):
   R=dfs(Q,k+1)
   if R is not None:return R
  return None
 t=time.monotonic();R=dfs(P,0)
 return R,[dict(x)for x in stats],time.monotonic()-t
if __name__=='__main__':
 H=json.load(open('a50-target-q7-sorted.json'))
 for i,(tight,P)in enumerate(H):
  stats=[collections.Counter()for _ in range(4)]
  def dfs(P,k):
   if k==4:return P if cover(P) else None
   for Q in solve_stage(P,k,[0,16,12,4][k],stats):
    R=dfs(Q,k+1)
    if R is not None:return R
   return None
  t=time.monotonic();R=dfs(P,1);print(i,'tight',tight,'WITNESS' if R else 'NO_OR_CAP',[dict(x)for x in stats],'sec',round(time.monotonic()-t,3),flush=True)
  if R:print('WITNESS',R,flush=True);json.dump(R,open('a50-witness.json','w'));break
