"""Exact necessary partition of the 48 free core ports induced by
distance<=3 from the twelve saturated core vertices.

For port p, N(p) is the saturated vertices adjacent to p, and D(p) the
saturated vertices farther than 3 within the core. Every D(p) needs a
length-3 path p--outer-bin--core-port--s; thus each interface bin S must
satisfy union D(p) subset union N(p). Enumerate only valid bins of <=5.
"""
import itertools as it,json,collections,time,pathlib
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def data():
 j=json.load(open(pathlib.Path(__file__).resolve().parent.parent/'certificates/source-nearmiss-77.json'))
 A=[set() for _ in range(60)]
 for a,b in j['edges']:
  if b<60:A[a].add(b);A[b].add(a)
 S=[i for i in range(60) if len(A[i])==5];P=[i for i in range(60) if len(A[i])<5]
 assert len(S)==12 and len(P)==48 and all(len(A[i])==4 for i in P)
 D=[];N=[]
 for p in P:
  seen={p}
  for _ in range(3):seen|=set.union(*(A[v] for v in seen))
  D.append(sum(1<<i for i,s in enumerate(S) if s not in seen))
  N.append(sum(1<<i for i,s in enumerate(S) if s in A[p]))
 assert all(D)
 return A,S,P,D,N
def bins():
 A,S,P,D,N=data();good=[];counts=collections.Counter();bad=0
 t=time.monotonic()
 def visit(start,chosen,need,cov):
  nonlocal bad
  if chosen:
   if need&~cov==0:good.append(tuple(P[i] for i in chosen));counts[len(chosen)]+=1
   else:bad+=1
  if len(chosen)==5:return
  for i in range(start,48):visit(i+1,chosen+[i],need|D[i],cov|N[i])
 visit(0,[],0,0)
 print('candidate bin sizes',dict(counts),'valid',len(good),'rejected',bad,'seconds',time.monotonic()-t)
 return P,good

def exactcover(P,good):
 pool=IDPool();vars=[pool.id(S) for S in good]
 cla=[]
 for p in P:
  xs=[v for v,S in zip(vars,good) if p in S]
  cla+=CardEnc.equals(xs,1,vpool=pool,encoding=EncType.seqcounter).clauses
 # Enumerate partitions (if feasible small) and histogram of number/size of bins.
 hist=collections.Counter();examples=[]
 with Solver(name='cadical153',bootstrap_with=cla) as sat:
  t=time.monotonic()
  for j in range(100001):
   if not sat.solve():print('EXHAUSTED',j,'seconds',time.monotonic()-t);break
   sol=set(sat.get_model());chosen=[(x,S) for x,S in zip(vars,good) if x in sol]
   hist[tuple(sorted(collections.Counter(len(S) for _,S in chosen).items()))]+=1
   if len(examples)<3:examples.append([S for _,S in chosen])
   sat.add_clause([-x for x,S in chosen])
  else:print('CAP 100001 partitions (not exhaustive)')
 print('histogram',hist,'examples',examples)
 return hist
if __name__=='__main__':
 P,good=bins();exactcover(P,good)

def propagate_bins():
    """Instead of scanning subsets, choose an uncovered required saturated
    vertex and branch only on its <=5 covering ports. Valid groups can be
    extended, and visited subsets are memoized. Exact because every extension
    must include a covering port for the selected unsatisfied requirement."""
    A,S,P,D,N=data()
    covering=[sum(1<<j for j,m in enumerate(N) if m>>i&1) for i in range(len(S))]
    found=set();seen=set()
    full=(1<<len(P))-1
    t=time.monotonic()
    def visit(chosen,need,cov,minimum):
        if chosen in seen:return
        seen.add(chosen)
        missing=need&~cov
        if not missing:
            found.add(tuple(P[i] for i in range(len(P)) if chosen>>i&1))
        if chosen.bit_count()==5:return
        candidates=full & ~chosen & ~((1<<minimum)-1)
        if missing:
            # smallest remaining cover choices among currently uncovered bits.
            candidates=min((candidates&covering[i] for i in range(len(S)) if missing>>i&1),key=int.bit_count)
        while candidates:
            bit=candidates&-candidates;candidates-=bit
            i=bit.bit_length()-1
            visit(chosen|bit,need|D[i],cov|N[i],minimum)
    for i in range(len(P)):
        visit(1<<i,D[i],N[i],i)
    print('closure-propagated bins',len(found),'states',len(seen),'seconds',time.monotonic()-t,flush=True)
    return sorted(found)
