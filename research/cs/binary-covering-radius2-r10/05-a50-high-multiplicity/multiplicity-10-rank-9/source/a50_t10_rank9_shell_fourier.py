from math import comb
import numpy as np
def K(k,w):return sum((-1)**i*comb(w,i)*comb(10-w,k-i)for i in range(max(0,k-(10-w)),min(k,w)+1))
def hull(P):
 P=sorted(set(P))
 def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
 lo=[];hi=[]
 for p in P:
  while len(lo)>1 and cross(lo[-2],lo[-1],p)<=0:lo.pop()
  lo.append(p)
 for p in P[::-1]:
  while len(hi)>1 and cross(hi[-2],hi[-1],p)<=0:hi.pop()
  hi.append(p)
 return lo[:-1]+hi[:-1]
it=iter(map(int,open('a50-t10-rank9-twosided-max-options.in').read().split()))
for r in range(next(it)):
 g=next(it);M=[next(it)for _ in range(4)];O={}
 for k in range(11):
  for a in range(2):O[k,a]=[[next(it)for _ in range(4)]for j in range(next(it))]
 v=M[2]-M[3]
 if v not in (8,10):continue
 data=np.load(f'a50-t10-rank9-shellflow-v{v}.npz');idx=data['ids'];A=data['A'][idx[:,0]].astype(np.int64);B=data['B'][idx[:,1]].astype(np.int64)
 for a in (0,10):
  good=np.ones(len(idx),dtype=bool)
  for k in range(1,6):
   coeff=np.array([K(k,w)for w in (3,5,7,9)])
   X=A@coeff;Y=B@coeff;N=comb(10,k)
   P=hull([(z[2],z[3])for z in O[k,(a==10)*(k%2)]])
   for p,q in zip(P,P[1:]+P[:1]):
    good&=((q[0]-p[0])*(Y-N*p[1])-(q[1]-p[1])*(X-N*p[0])>=0)
   print(v,a,k,int(good.sum()),flush=True)
  np.savez(f'a50-t10-rank9-shell-fourier-v{v}-a{a}.npz',A=A[good],B=B[good])
