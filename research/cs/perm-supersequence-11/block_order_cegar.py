"""Pivot block multiset ordering CEGAR, adapting Davies's published
token-order escape-clause idea. All cut failures are exact subset-DP.
No case excluded on a budget cap.
"""
from pathlib import Path
import bisect,itertools,time,json,sys,functools
from pysat.formula import CNF,IDPool
from pysat.solvers import Solver
from single_insert import dp
from block_templates import templates

def warm_order(rows,src,piv):
 w=list(map(int,Path(src).read_text().split()))
 B,O=templates(w,piv);n=len(rows[0]);r=len(rows);best=None
 for rev in (False,True):
  b=B[::-1]if rev else B;o=[x[::-1]for x in O[::-1]]if rev else O
  if len(b)!=r:continue
  cost=[[sum(abs(b[g][i]-rows[g][j])for g in range(r))for j in range(n)]for i in range(n)]
  @functools.lru_cache(None)
  def match(i,S):
   if i==n:return(0,())
   return min((cost[i][j]+z[0],(j,)+z[1])for j in range(n)if not S>>j&1 for z in [match(i+1,S|1<<j)])
  v,m=match(0,0)
  if best is None or v<best[0]:best=(v,m,o)
 if best is None:return [[j for j,c in enumerate(row)for _ in range(c)]for row in rows]
 _,m,o=best;W=[]
 for g,row in enumerate(rows):
  R=row[:];z=[]
  for i in o[g]:
   j=m[i]
   if R[j]:R[j]-=1;z.append(j)
  for j,c in enumerate(R):z.extend([j]*c)
  W.append(z)
 return W

def solve(template,budget=20000,roundcap=150):
 rows=template['rows'];src,piv,typ=template['source'];n=len(rows[0]);M=(1<<n)-1;R=len(rows);st=time.monotonic()
 letter=[];group=[];blocks=[];perblock=[]
 for g,row in enumerate(rows):
  block=[];copies=[[]for _ in range(n)]
  for c,k in enumerate(row):
   for _ in range(k):i=len(letter);letter.append(c);group.append(g);block.append(i);copies[c].append(i)
  blocks.append(block);perblock.append(copies)
 P=IDPool();F=CNF();before={}
 def rel(i,j):
  if i==j:return False
  if group[i]!=group[j]:return group[i]<group[j]
  if letter[i]==letter[j]:return i<j
  if i<j:return before[i,j]
  return -before[j,i]
 for B in blocks:
  for i,j in itertools.combinations(B,2):
   if letter[i]!=letter[j]:before[i,j]=P.id(('before',i,j))
  def add(cl):
   if any(x is True for x in cl):return
   F.append([x for x in cl if x is not False])
  def neg(x):return not x if isinstance(x,bool)else -x
  for i,j,k in itertools.combinations(B,3):
   x=rel(i,j);y=rel(j,k);z=rel(i,k)
   add([neg(x),neg(y),z]);add([x,y,neg(z)])
 o=warm_order(rows,src,piv);phases=[]
 for g,B in enumerate(blocks):
  curs=[0]*n;order=[]
  for c in o[g]:order.append(perblock[g][c][curs[c]]);curs[c]+=1
  pos={i:j for j,i in enumerate(order)}
  for i,j in itertools.combinations(B,2):
   if (i,j)in before:phases.append(before[i,j]if pos[i]<pos[j]else -before[i,j])
 print('template',typ,'blocks',[sum(x)for x in rows],'vars',F.nv,'clauses',len(F.clauses),flush=True)
 def extreme(order,reverse):
  if reverse:order=order[::-1]
  L=len(order);positions=[[]for _ in range(n)]
  for j,i in enumerate(order):positions[letter[i]].append(j)
  E=[0]*(M+1);why=[() for _ in range(M+1)]
  for S in range(1,M+1):
   q=S;v=0;reason=()
   while q:
    b=q&-q;q^=b;x=b.bit_length()-1;pr=S^b;p=E[pr]
    if p>L:E[S]=L+1;why[S]=why[pr];break
    ls=positions[x];i=bisect.bisect_left(ls,p);e=ls[i]+1 if i<len(ls)else L+1
    if e<=v:continue
    w=why[pr]
    if i:
     t=order[ls[i-1]];u=order[p-1];c=rel(u,t)if reverse else rel(t,u)
     assert c is not False
     if c is not True:w=w+(-c,)
    v=e;reason=w
    E[S]=v;why[S]=reason
    if e>L:break
  return E,why,L
 learned=set();best=1000000
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.set_phases(phases)
  for it in range(roundcap):
   s.conf_budget(budget);r=s.solve_limited()
   if r is not True:return r,None,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   Z=set(x for x in s.get_model()if x>0);O=[]
   for B in blocks:
    def pred(t):
     z=0
     for u in B:
      if u==t:continue
      v=rel(u,t);z+=v is True or (v is not False and (v in Z if v>0 else -v not in Z))
     return z
    O.append(sorted(B,key=pred))
   prefix=[[]]
   for B in O:prefix.append(prefix[-1]+B)
   suffix=[[] for _ in range(R+1)]
   for j in range(R-1,-1,-1):suffix[j]=O[j]+suffix[j+1]
   L=[extreme(prefix[j+1],False)for j in range(R-1)]
   U=[extreme(suffix[j+1],True)for j in range(R-1)]
   bad=0;raw=set()
   def add(w):
    k=tuple(sorted(set(w)));raw.add(k)
   E,W,k=L[-1]
   for S in range(1,M+1):
    if E[S]>k:bad+=1;add(W[S])
   E,W,k=U[0]
   for S in range(1,M+1):
    if E[S]>k:bad+=1;add(W[S])
   for j in range(R-2):
    E,W,k=L[j];T,V,l=U[j+1]
    for S in range(M+1):
     if E[S]>k and T[M^S]>l:bad+=1;add(W[S]+V[M^S])
   if not bad:
    w=[]
    for g,B in enumerate(O):
     w.extend(letter[i]+1 for i in B)
     if g<R-1:w.append(n+1)
    assert len(w)==100 and dp(w,list(range(1,n+2)))[-1]<=100
    return True,w,('rounds',it,'learned',len(learned),'seconds',time.monotonic()-st)
   raw-=learned;assert raw
   # A failed model must violate each proposed escape clause.
   assert all(not any((x in Z if x>0 else -x not in Z)for x in C)for C in raw)
   keep=[];short=[]
   for c in sorted(raw,key=lambda x:(len(x),x)):
    cs=set(c)
    if any(p<=cs for p in short):continue
    keep.append(c)
    if len(c)<=7:short.append(cs)
    if len(keep)>=1000:break
   for cl in keep:s.add_clause(list(cl));learned.add(cl)
   if bad<best:best=bad
   if it%10==0:print('round',it,'bad cuts',bad,'best',best,'learned',len(learned),'seconds',time.monotonic()-st,flush=True)
 return None,None,('round cap',roundcap,'best bad',best,'learned',len(learned),'seconds',time.monotonic()-st)
if __name__=='__main__':
 i=int(sys.argv[1]);budget=int(sys.argv[2])if len(sys.argv)>2 else 20000;T=json.load(open('block-survivors.json'))[i]
 r,w,I=solve(T,budget);print('RESULT template',i,r,I,flush=True)
 if w:Path('answer-block-order-'+str(i)+'.txt').write_text(' '.join(map(str,w))+'\n')
