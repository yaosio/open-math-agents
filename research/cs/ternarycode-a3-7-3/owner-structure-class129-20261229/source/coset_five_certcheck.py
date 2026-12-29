"""Independent replay: regenerate admissible occupancies by weak
compositions and directly reconstruct conflict shifts. Exact PSD minors."""
from itertools import combinations,product
from pathlib import Path
import json,sys,time
import numpy as np
from coset_five_weighted import V4,W,D,roots,det
from coset_five_normalization import TYPES,base,P,normalize,ballrows,facerows
from coset_five_occupancy import counts
from coset_five_subsupport import strong_constraints
from coset_five_hall_constraints import hole_constraints as hall_constraints
names=sys.argv[1:];J=json.load(open('/tmp/a373-coset-five-normalization.json'));covered=set();t=time.monotonic()
def independent_counts(T,s,strong=False,hall=False):
 R=hall_constraints(T,s) if hall else strong_constraints(T,s) if strong else [(r,81) for r in sorted(ballrows(T,s)|facerows(T,s))]
 A=np.array([r for r,cap in R],dtype=np.int64);upper=np.array([cap for r,cap in R],dtype=np.int64)
 lo=np.array([max([1]+[100-cap for r,cap in R if all(x in (0,1) for x in r) and sum(r)==4 and not r[j]]) for j in range(5)])
 M=100-int(lo.sum());chunks=[]
 if M<0:return np.empty((0,5),np.int64)
 # independent enumeration of all weak compositions using 4 separators
 # and vectorized compatibility, rather than interval pruning.
 it=combinations(range(M+4),4)
 import itertools
 while True:
  V=list(itertools.islice(it,100000))
  if not V:break
  C=np.diff(np.column_stack([np.full(len(V),-1),np.array(V,dtype=np.int64),np.full(len(V),M+4)]),axis=1)-1+lo
  C=C[np.all(C<=81,axis=1)&np.all(C@A.T<=upper,axis=1)]
  if len(C):chunks.append(C)
 return np.concatenate(chunks) if chunks else np.empty((0,5),np.int64)
def direct_shifts(T,s):
 T=np.array(T);H=np.array([P[i] for i in s]).T;syn=W@H.T%3
 L=W[np.all(syn==0,axis=1)];assert len(L)==81
 B=[];span=np.zeros((1,7),np.int64)
 for w in L:
  if np.any(np.all(span==w,axis=1)):continue
  B.append(w);span=np.concatenate([(span+d*w)%3 for d in range(3)])
  if len(span)==81:break
 assert len(B)==4
 assert len({tuple(w) for w in span})==81
 reps=[W[np.flatnonzero(np.all(syn==a,axis=1))[0]] for a in T]
 shifts=set()
 for i,j in combinations(range(5),2):
  for u in V4:
   v=(reps[j]-reps[i]+u@np.array(B))%3
   if 1<=np.count_nonzero(v)<=2:shifts.add((i,j,tuple(map(int,u))))
 return shifts
for name in names:
 for r in json.load(open(name)):
  if not r['excluded']:continue
  i=r['i'];assert i not in covered;assert J[i]['type']==r['type'] and J[i]['s']==r['s']
  T=base+[tuple(r['type'])];s=tuple(r['s']);C=independent_counts(T,s,r.get("strong",False),r.get("hall",False))
  # Independent occupancy count must match the proposing algorithm.
  if r.get('empty'):assert len(C)==0;covered.add(i);continue
  assert len(C)==r['counts']
  E=[(i,j,tuple(u)) for i,j,u in r['edges']];assert set(E)==direct_shifts(T,s) and len(E)==len(set(E))
  ww=list(map(int,r['weights']));ds=list(map(int,r['diagonal']));Q=np.zeros((5,5),dtype=np.int64)
  for z,(a,b,u) in enumerate(E):Q[a,b]+=ww[z];Q[b,a]+=ww[z]
  m=int((np.einsum('ij,jk,ik->i',C,Q,C)-(C*(81-C))@np.array(ds)).min());assert m==r['margin']>0
  mins=[10**60]*5
  for chi in V4[1:]:
   B=[[(ds[i] if i==j else 0,0) for j in range(5)] for i in range(5)]
   for z,(a,b,u) in enumerate(E):
    xx,yy=roots[sum(int(x)*int(y) for x,y in zip(chi,u))%3];x,y=B[a][b];x+=ww[z]*xx;y+=ww[z]*yy;B[a][b]=x,y;B[b][a]=x-y,-y
   for k in range(1,6):
    x,y=det([row[:k] for row in B[:k]]);assert y==0 and x>0;mins[k-1]=min(mins[k-1],x)
  assert mins==r['mins'];covered.add(i);print(i,'confirmed',len(C),'strict margin',m,flush=True)
print('verified',len(covered),'time',time.monotonic()-t,flush=True)
