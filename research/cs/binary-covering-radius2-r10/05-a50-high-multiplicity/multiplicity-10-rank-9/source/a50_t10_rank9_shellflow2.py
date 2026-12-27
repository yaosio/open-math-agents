from math import comb
from itertools import product
from collections import Counter
# exact four shell populations in affine simplex, all odd masks except weight1
W=(3,5,7,9);H=(2,4,6,8,10)
def counts(n):
 for a in range(n+1):
  for b in range(n-a+1):
   for c in range(n-a-b+1):
    d=n-a-b-c
    if d<=10:yield (a,b,c,d)
def pairmask(w,z):
 return sum(1<<i for i,h in enumerate(H) if abs(w-z)<=h<=min(w+z,20-w-z))
def cap_sub(P,Q=None):
 c=[0]*32
 if Q is None:
  for i,x in enumerate(P):
   for j in range(i,4):
    n=comb(x,2) if i==j else x*P[j]
    c[pairmask(W[i],W[j])]+=n
 else:
  for i,x in enumerate(P):
   for j,y in enumerate(Q):c[pairmask(W[i],W[j])]+=x*y
 # Hall criterion for meeting demand in all combinations of bins
 return tuple(sum(c[k]for k in range(1,32)if k&m)for m in range(1,32))
def ds(P):
 return tuple(sum(x*(w if h==w-1 else 10-w if h==w+1 else 0)for w,x in zip(W,P))for h in H)
def main():
 import numpy as np
 for v in [8,10]:
  p=(30+v)//2;q=30-p
  A=np.array(list(counts(p)),dtype=np.int32);B=np.array(list(counts(q)),dtype=np.int32)
  masks=np.array([[int(pairmask(w,z)&m!=0)for z in W]for m in range(1,32)for w in W],dtype=np.int32).reshape(31,4,4)
  D=np.array([[w if h==w-1 else 10-w if h==w+1 else 0 for h in H] for w in W])
  dA=A@D;dB=B@D
  a=np.array([cap_sub(x)for x in A]);b=np.array([cap_sub(x)for x in B])
  bins=np.array([comb(10,h)for h in H],dtype=np.int64);DA=dA[:,None,:];DB=dB[None,:,:];D=DA+DB;R=np.maximum(0,bins[None,None,:]-D);R[:,:,0]=0
  def mincoll(C):
   q=C//bins;r=C%bins;return (bins*q*(q-1)+2*r*q).sum(axis=-1)
  ss=(mincoll(DA)+mincoll(DB)+3)//4;tot=(mincoll(D)+3)//4
  R[:,:,0]=ss
  Q=np.array([[m>>i&1 for m in range(1,32)]for i in range(5)])
  req=R@Q
  good=np.all(req<=a[:,None,:]+b[None,:,:],axis=2)
  need=R.copy();need[:,:,0]=0;req0=need@Q
  limsame=np.full(good.shape,10000,dtype=np.int64);limcross=limsame.copy()
  for i,M in enumerate(masks):
   c=A@M@B.T
   good&=req0[:,:,i]<=c
   if (i+1)&1:
    limsame=np.minimum(limsame,a[:,None,i]+b[None,:,i]-req0[:,:,i])
    limcross=np.minimum(limcross,c-req0[:,:,i])
  good&=limsame+limcross>=tot
  ids=np.argwhere(good);print(v,len(A)*len(B),len(ids),len({tuple(A[i]+B[j])for i,j in ids}),flush=True)
  np.savez(f"a50-t10-rank9-shellflow2-v{v}.npz",A=A,B=B,ids=ids)
if __name__=='__main__':main()
