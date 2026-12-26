"""32 full plus four singleton partial orbits. If a 102-word fully invariant
code is impossible, four singleton partial orbits in a 100-code must form a
clique of conflicts: otherwise fill two compatible orbits to get 102.
Enumerate K4 orbit types, find actual mutually compatible exception choices.
"""
import numpy as np,itertools,time,json,sys
def key(vs,s):
 result=None
 for perm in itertools.permutations(range(3)):
  A=np.array([vs[i] for i in perm],dtype=int).T
  off=tuple(sorted(min(tuple(map(int,r)),tuple(map(int,(-r)%3))) for r in A[s:]))
  for e in [1,2]:
   for q in itertools.product(range(3),repeat=3):
    on=tuple(sorted(map(tuple,(e*A[:s]+q)%3)))
    k=(on,off)
    if result is None or k<result:result=k
 return result
def generate(s):
 t=time.monotonic();v=np.array([1]*s+[0]*(7-s),np.int8);W=np.array([(0,*w) for w in itertools.product(range(3),repeat=6)],np.int8);E=np.zeros((729,729),bool)
 for k in range(3):E|=np.count_nonzero(W[:,None,:]!=(W[None,:,:]+k*v)%3,axis=2)<3
 np.fill_diagonal(E,False)
 I=np.flatnonzero(E[0]); choices={i:[(W[i]+k*v)%3 for k in range(3) if np.count_nonzero((W[i]+k*v)%3)>=3] for i in I}
 raw=valid=0;types={}
 for i,j,k in itertools.combinations(I,3):
  if not (E[i,j] and E[i,k] and E[j,k]):continue
  raw+=1
  ok=[(a,b,c) for a,b,c in itertools.product(choices[i],choices[j],choices[k]) if np.count_nonzero(a!=b)>=3 and np.count_nonzero(a!=c)>=3 and np.count_nonzero(b!=c)>=3]
  if not ok:continue
  valid+=1
  # Cache faster invariant before full orbit canonicalization? actual
  # number of valid combos small enough here; one canonical case covers all
  # distinct assignments within this geometry for full orbit compatibility.
  K=key([W[i],W[j],W[k]],s)
  types.setdefault(K,(int(i),int(j),int(k),[x.tolist() for x in ok[0]]))
 data=[]
 for i,j,k,ex in types.values():
  eligible=[int(z) for z in np.flatnonzero(~(E[0]|E[i]|E[j]|E[k])) if z not in [0,i,j,k]]
  data.append(dict(i=i,j=j,k=k,exceptions=ex,allowed=len(eligible)))
 print('s',s,'K4 raw',raw,'valid',valid,'types',len(types),'eligible',min([a['allowed'] for a in data],default=0),max([a['allowed'] for a in data],default=0),'sec',time.monotonic()-t,flush=True)
 json.dump(data,open(f'almost-four-s{s}.json','w'),indent=2)
if __name__=='__main__':generate(int(sys.argv[1]))
