"""Structured near-symmetry construction of 100 ternary words.
An order-three translation v of support s>=3 has independent 3-word orbits.
If a whole selected orbit is compatible with even one word of another orbit
then it is compatible with that entire orbit. Two conflicting partial orbits
with >3 selected words in total are impossible (a perfect matching of
conflicts is induced by translation). With 32 full orbits and 4 exceptional
words split 2+1+1, the only new case relative to a hypothetical no-102
invariant bound is three pairwise-conflicting partial orbits.
We test this triangle family without claiming that it covers every 100-code.
"""
import itertools,numpy as np,time,json,sys
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
def canon(x,y,s):
 # Independent choice of representative (shift in support), common sign
 # on support to preserve direction, support/non-support permutations,
 # independent signs on non-support, and interchange singleton orbits.
 best=None
 for swap in [False,True]:
  if swap:x,y=y,x
  off=tuple(sorted(min((int(a),int(b)),((-int(a))%3,(-int(b))%3)) for a,b in zip(x[s:],y[s:])))
  for e in [1,2]:
   for a,b in itertools.product(range(3),repeat=2):
    on=tuple(sorted(((e*int(j)+a)%3,(e*int(k)+b)%3) for j,k in zip(x[:s],y[:s])))
    key=(on,off)
    if best is None or key<best:best=key
 return best
def main(s,run=False):
 start=time.monotonic();v=np.array([1]*s+[0]*(7-s),np.int8);W=np.array([(0,*w) for w in itertools.product(range(3),repeat=6)],np.int8);N=len(W)
 E=np.zeros((N,N),bool)
 for k in range(3):E|=np.count_nonzero(W[:,None,:]!=(W[None,:,:]+k*v)%3,axis=2)<3
 np.fill_diagonal(E,False)
 def dist(a,b):return np.count_nonzero(a!=b)
 def choices(i):return [w for j in range(3) if (w:=(W[i]+j*v)%3) is not None and dist(w,W[0])>=3 and dist(w,v)>=3]
 neighbors=np.flatnonzero(E[0]); valid={i:choices(i) for i in neighbors if choices(i)}
 # A conflicting orbit has at most one singleton compatible with two anchors.
 assert all(len(a)==1 for a in valid.values())
 triangle_count=0;compatible_count=0;types={}
 for i,j in itertools.combinations(neighbors,2):
  if not E[i,j]:continue
  triangle_count+=1
  if i not in valid or j not in valid or dist(valid[i][0],valid[j][0])<3:continue
  compatible_count+=1;key=canon(W[i],W[j],s);types.setdefault(key,(int(i),int(j)))
 data=[]
 for i,j in types.values():
  allow=np.flatnonzero(~(E[0]|E[i]|E[j]));allow=[int(x) for x in allow if x not in [0,i,j]]
  data.append({'i':i,'j':j,'allowed':len(allow),'singleton1':valid[i][0].tolist(),'singleton2':valid[j][0].tolist()})
 print('support',s,'neighbors',len(neighbors),'admissible singleton orbits',len(valid),'raw triangles',triangle_count,'valid triples',compatible_count,'canonical families',len(types),'pool range',min([r['allowed'] for r in data],default=0),max([r['allowed'] for r in data],default=0),'seconds',time.monotonic()-start,flush=True)
 json.dump(data,open(f'almost-s{s}-triangles.json','w'),indent=2)
 if not run:return
 for q,(i,j) in enumerate(types.values()):
  allowed=np.flatnonzero(~(E[0]|E[i]|E[j]));allowed=[int(x) for x in allowed if x not in [0,i,j]]
  if len(allowed)<32:continue
  vp=IDPool();a={x:vp.id(x) for x in allowed};cl=[]
  for u,z in itertools.combinations(allowed,2):
   if E[u,z]:cl.append([-a[u],-a[z]])
  cl.extend(CardEnc.atleast(lits=list(a.values()),bound=32,vpool=vp,encoding=EncType.totalizer).clauses)
  t=time.monotonic()
  with Solver(name='cadical195',bootstrap_with=cl) as solver:
   solver.conf_budget(100000);r=solver.solve_limited()
   print('s',s,'case',q,'pool',len(allowed),'result',r,'conflicts',solver.accum_stats()['conflicts'],'seconds',time.monotonic()-t,flush=True)
   if r:
    model=set(solver.get_model());C=[W[0],v,valid[i][0],valid[j][0]]
    for z in allowed:
     if a[z] in model:C.extend([(W[z]+k*v)%3 for k in range(3)])
    assert len(C)>=100 and min(dist(x,y) for x,y in itertools.combinations(C,2))>=3
    with open('ANSWER-almost-translation.txt','w') as f:f.writelines(''.join(map(str,w))+'\n' for w in C)
    return
if __name__=='__main__':main(int(sys.argv[1]),len(sys.argv)>2)
