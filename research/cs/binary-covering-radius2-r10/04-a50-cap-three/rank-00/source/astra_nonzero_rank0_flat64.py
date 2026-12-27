from astra_nonzero_rank0_local import *
from itertools import product
from collections import Counter
from functools import cache
import numpy as np,json
def sgn(x,y):return (-1)**((x&y).bit_count())
def inv(v,i):return sum(x*sgn(i,j)for j,x in enumerate(v))
@cache
def radical_orbits():
 G=[]
 for a,b,c in product(range(1,8),repeat=3):
  p=tuple((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)for i in range(8))
  if len(set(p))==8:G.append(p)
 assert len(G)==168
 seen=set();out=[]
 for v in product((1,-3,5,-7),repeat=7):
  if v in seen:continue
  Y=(25,)+v
  seen.update(tuple(Y[p[j]]for j in range(1,8))for p in G)
  out.append(Y)
 assert len(seen)==4**7
 return out
def make_flat(d,D,t,Y,cell):
 R,m,n1,n3,n5,k,O2=t;P=202+2*D
 if any(Y[1:].count(v)>z for v,z in zip((1,-3,5,-7),(n1,n3,n5,k))):return
 W=[2*v for v in Y];E=[202]+[2*y*y-24 for y in Y[1:]];S=[0]+[int(y==-7)for y in Y[1:]];RR=[1]+[int(abs(y)in(1,7))for y in Y[1:]]
 if any(inv(W,j)<0 or inv(W,j)%8 or inv(E,j)<0 or inv(E,j)%8 for j in range(8)):return
 n=[inv(W,j)//8 for j in range(8)];em=[inv(E,j)//8 for j in range(8)]
 if n[0]<m or any(em[j]<(64 if j==cell else 0)or em[j]>(192 if j==cell else 256)or em[j]%2 for j in range(8)):return
 E0=202-d;C=O2//2-P
 ac=Counter({0:512-(50-(d+1)),1:48-2*d,2:d+1});ac[m]-=1
 ec=Counter({0:822+D,1:202-2*D,2:D});ec[0]-=1;ec[d]-=1
 ae=(202*50+sum(2*y*(2*y*y-24)*n for y,n in zip((1,-3,5,-7),(n1,n3,n5,k))))//512
 b=[64-int(j==0)for j in range(8)]
 for j in range(8):b += [n[j]-int(j==0)*m,em[j]-int(j==0)*d,64*inv(S,j)-int(j==0)*k,64*inv(RR,j)-int(j==0)*R]
 b += [ac[i]for i in range(3)]+[ec[i]for i in range(3)]+[O2//2-d*d,512*k-k*k,-14*k-m*k,74*k-d*k,512*R-R*R,ae-m*d]
 cols=[]
 for j in range(8):
  for A in range(3):
   for e0 in range(3):
    for e1 in range(e0,3):
     e=e0+e1
     if e%2!=int(j==cell):continue
     for V in range(-k,k+1,2):
      H=32*A+4*(1+V)-16*e
      if abs(H)>R or (R+H)%2 or not all(rmweight((R+s*H)//2,8,3)for s in(-1,1)):continue
      col=[int(i==j)for i in range(8)]+[v if i==j else 0 for i in range(8)for v in(A,e,V,H)]
      col += [int(A==i)for i in range(3)]+[int(e0==i)+int(e1==i)for i in range(3)]+[e*e,V*V,A*V,e*V,H*H,A*e]
      cols.append(col)
 return np.array(cols,dtype=np.int64).T,b
if __name__=='__main__':
 x=json.load(open('astra-nonzero-rank0-local.json'))['live'];out=[];live=[];tot=0
 for d,D,t,_ in x:
  if D not in (56,59,62,65,68):continue
  for Y in radical_orbits():
   for cell in ([0]if d==1 else range(1,8)):
    q=make_flat(d,D,t,Y,cell)
    if q is None:continue
    E,b=q;tot+=1;y=cert_group(E,b,8)if E.size else(None,-1)
    (out if y else live).append([d,D,t,Y,cell,y[0]if y else None])
  print(d,D,'total',tot,'bad',len(out),'live',len(live),flush=True)
 json.dump({'excluded':out,'live':live},open('astra-nonzero-rank0-flat64.json','w'))
