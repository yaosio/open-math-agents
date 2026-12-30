"""Independent literal check on random 100-word sets (minimum distance
not needed for covariance identity). Covers every conjugate character."""
import numpy as np,itertools
rng=np.random.default_rng(3737);F=np.array(list(itertools.product(range(3),repeat=7)),dtype=np.int64)
for seed in range(4):
 W=F[rng.choice(2187,100,replace=False)]
 mu=W.sum(0)%3;Q=(W.T@W-np.outer(mu,mu))%3
 counts=np.bincount(np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2).ravel(),minlength=8);T=np.zeros(8,dtype=np.int64);actual=np.zeros(8,dtype=np.int64)
 def walk(i,k,q,L,a):
  if i==7:
   if not k:return
   x=np.array(a);v=int(x@Q@x%3);assert q==v
   n=np.bincount((W@x)%3,minlength=3);num=int(3*(n@n)-10002);assert num%6==0
   z=num//6;assert z>=0 and z%3==(2*q)%3
   T[k]+=2*q%3;actual[k]+=z
   return
  walk(i+1,k,q,L,a+[0])
  for x in ((1,2) if k else (1,)):
   z=(q+Q[i,i]-x*L[i])%3;V=(L+x*Q[i])%3
   walk(i+1,k+1,z,V,a+[x])
 walk(0,0,0,np.zeros(7,dtype=np.int64),[])
 assert np.all(T<=actual) and np.all((actual-T)%3==0)
 print('verified random',seed,'charges',T.tolist(),'energies',actual.tolist())
