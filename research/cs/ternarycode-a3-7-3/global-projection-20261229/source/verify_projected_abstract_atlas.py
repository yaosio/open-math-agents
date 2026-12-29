"""Independent numpy downward closure; exact all-edge minimum classification."""
import numpy as np,itertools,time,json
expected={}
for line in open('/tmp/a373-projected-abstract-atlas.txt'):
 k,*d=map(int,line.split());expected.setdefault(k,set()).add(tuple(d))
for k in range(2,7):
 t=time.monotonic();E=list(itertools.combinations(range(k),2));m=len(E);P=np.array(list(itertools.product(range(3),repeat=k)),dtype=np.int8);S=np.unique(np.array([P[:,i]!=P[:,j] for i,j in E]).T,axis=0).astype(np.int32)
 N=3**m;a=np.zeros(N,np.bool_);digits=3**np.arange(m,dtype=np.int32);D=S@digits
 a[(D[:,None]+D[None,:]).ravel()]=True
 # Independent vectorized downward closure at each digit.
 Q=a.reshape((3,)*m)
 for axis in range(m):
  R=np.moveaxis(Q,axis,0);R[1]|=R[2];R[0]|=R[1]
 sub=~Q.copy()
 for axis in range(m):
  A=np.moveaxis(Q,axis,0);B=np.moveaxis(sub,axis,0);B[1]&=A[0];B[2]&=A[1]
 b=np.flatnonzero(sub.reshape(-1));maps=[]
 for p in itertools.permutations(range(k)):
  maps.append([E.index(tuple(sorted((p[i],p[j])))) for i,j in E])
 maps=np.array(maps,dtype=np.int32);reps=set()
 for x in b:
  d=(x//digits)%3;use={i for a,z in zip(E,d) if z for i in a}
  if len(use)!=k:continue
  q=int(np.min(d[maps]@digits));reps.add(tuple(map(int,(q//digits)%3)))
 assert reps==expected.get(k,set()),(k,reps,expected.get(k))
 print(k,'infeasible',int((~Q).sum()),'reps',len(reps),'seconds',time.monotonic()-t,flush=True)
