from pathlib import Path
from itertools import product
import numpy as np
def evals(k,S,dim):
 X=10-2*k
 if dim==9:
  a,b=S.T;F=2*X+a+b;G=a-b
  u=F*F+G*G-2*X*X-76;v=F*F-G*G-2*X*X-16
  assert np.all(u%4==0)and np.all(v%4==0)
  return (F,G),np.stack([u//4,v//4,a,b],axis=1),np.ones(len(S),bool)
 a,b,c,d=S.T;F=2*X+a+b+c+d;G=a-b+c-d;f=2*X+a+b-c-d;g=a-b-c+d
 U=F*F+G*G-2*X*X-76;V=F*F-G*G-2*X*X-16
 u=f*f+g*g-2*X*X-76;v=f*f-g*g-2*X*X-16
 ok=(U+u)%8==0;ok&=(U-u)%8==0;ok&=(V+v)%8==0;ok&=(V-v)%8==0
 return (F,G,f,g),np.stack([(U+u)//8,(V+v)//8,a,b,(U-u)//8,(V-v)//8,c,d],axis=1),ok
for dim in [9,8]:
 T=4 if dim==9 else 8;it=iter(map(int,Path(f'a50-t10-rank{dim}-twosided-max-options.in').read_text().split()));R=next(it)
 for root in range(R):
  gh=next(it);M=np.array([next(it)for _ in range(T)])
  Sids=[2,3]if T==4 else [2,3,6,7];S=np.array(list(product(*(range(-M[i],M[i]+1,2)for i in Sids))),dtype=np.int64)
  G0=int(M[2]-M[3]+(M[6]-M[7]if T==8 else 0));gg=int(G0%4==0)
  for k in range(11):
   F,Q,ok=evals(k,S,dim)
   for ga in (0,1):
    B=ok.copy();B&=(abs(F[0])<=16)&(abs(F[1])<=G0)&(F[0]%4==(0 if ga else 2))&(F[1]%4==(0 if ga^gg else 2))
    if T==8:B&=(abs(F[2])<=16)&(abs(F[3])<=G0)&(F[2]%4==(0 if ga^gh else 2))&(F[3]%4==(0 if ga^gh^gg else 2))
    B&=np.all((abs(Q)<=M)&((Q-M)%2==0),axis=1)
    V=set(map(tuple,Q[B].tolist()));n=next(it);W={tuple(next(it)for _ in range(T))for _ in range(n)}
    assert V==W and len(W)==n,(dim,root,k,ga,len(V),len(W))
  print('PASS',dim,root,flush=True)
 assert next(it,None) is None
