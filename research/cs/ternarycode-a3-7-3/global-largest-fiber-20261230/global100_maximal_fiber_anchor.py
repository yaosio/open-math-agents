"""Complete WLOG disjunction by largest triple-cell occupancy H=5..8.
Fix ALL H words in a maximal cell, and condition every triple cell<=H.
Normalize a D3 pair from the cell preserving exceptional axis6, then
quotient full tail sets by all axis6-preserving Hamming isometries.
"""
import itertools,json,sys
from cnf_counter import CNF
P=tuple(itertools.product(range(3),repeat=4));W=list(itertools.product(range(3),repeat=7));X={w:i+1 for i,w in enumerate(W)}
hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
branches=[((3,4,5),(1,1,1,0,0,0,0)),((3,4,6),(1,1,1,0,0,0,0)),((2,3,4),(1,1,0,0,0,0,1))]
d=json.load(open(sys.argv[1]));mapping=json.load(open(sys.argv[2]));C=CNF(d['nv']);sels=[];archive=[]
occ={(tuple(T),tuple(y)):u for T,y,u in mapping['occ'] if len(T)==3}
def fullkey(A,free):
 dist=6 in free;perms=[p for p in itertools.permutations(range(4)) if not dist or p[3]==free.index(6)]
 best=None
 for root in A:
  Z=[tuple((x-y)%3 for x,y in zip(w,root)) for w in A]
  for p in perms:
   for sign in itertools.product((1,2),repeat=4):
    z=tuple(sorted(tuple(sign[j]*w[p[j]]%3 for j in range(4)) for w in Z))
    if best is None or z<best:best=z
 return dist,best
types={}
for T,a in branches:
 free=tuple(i for i in range(7) if i not in T);z=(0,)*4;b=tuple(a[i] for i in free);assert hd(z,b)==3
 good=[w for w in P if hd(w,z)>=3 and hd(w,b)>=3]
 def dfs(A,L):
  H=len(A)
  if H>=5:
   raw[H]+=1;key=(H,fullkey(A,free));types.setdefault(key,(T,a,tuple(sorted(A))))
  if H==8:return
  for i,w in enumerate(L):dfs(A+(w,),[x for x in L[i+1:] if hd(x,w)>=3])
 raw={h:0 for h in range(5,9)};dfs((z,b),good);print('branch',T,'raw h5..8',raw,flush=True)
for key,(T,a,A) in types.items():
 H=key[0];free=tuple(i for i in range(7) if i not in T);words=[]
 for w in A:
  x=[0]*7
  for i,z in zip(free,w):x[i]=z
  words.append(tuple(x))
 assert (0,)*7 in words and a in words
 sel=C.var();sels.append(sel)
 for w in words:C.add(-sel,X[w])
 if H<8:
  for u in occ.values():C.add(-sel,-u[H])
 archive.append((sel,H,T,a,words))
C.add(*sels);C.dump(sys.argv[3]);print('FULL largest-fiber orbits',{h:sum(k[0]==h for k in types) for h in range(5,9)},'total',len(sels),'new clauses',len(C.C),flush=True)
json.dump(dict(nv=C.n,nc=len(C.C),reps=archive),open(sys.argv[3]+'.meta','w'))
