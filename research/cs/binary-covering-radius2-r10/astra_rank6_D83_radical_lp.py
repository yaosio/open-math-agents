from astra_rank_bounds_cap16_rmweights import odd,rmweight
from astra_robust_farkas import cert_group
import json,numpy as np
def sig(i,j):return (-1)**((i&j).bit_count())
def inv(v,i):return sum(x*sig(i,j)for j,x in enumerate(v))
def make(t,Y,n):
 D,R,m,n1,n3,n5,k,_=t
 S=[0]+[int(y==-7)for y in Y[1:]]
 E=[202]+[2*y*y-24 for y in Y[1:]]
 RR=[1]+[int(y in (1,-7))for y in Y[1:]]
 if any(Y[1:].count(y)>a for y,a in zip((1,-3,5,-7),(n1,n3,n5,k))):return
 el=(202*8*50+sum(16*t*(2*t*t-24)*c for t,c in zip((1,-3,5,-7),(n1,n3,n5,k))))//1024
 b=[64-int(i==0)for i in range(16)]
 for i,n0 in enumerate(n):
  if inv(E,i)%16:return
  b += [8*n0-(m if i==0 else 0),64*n0-(m*m if i==0 else 0),64*inv(S,i)-(k if i==0 else 0),inv(E,i)//16,64*inv(RR,i)-(R if i==0 else 0)]
 b += [821+D,202-2*D,D,1024*k-k*k,-112*k-m*k,74*k,1024*R-R*R,el]
 cols=[]
 for i,n0 in enumerate(n):
  for v in range(-k,k+1,2):
   for L in range(-n0,n0+1,2):
    for e in ((0,1,2)if i==0 else(0,2)):
     h=8*L+4*(1+v)-32*e
     if abs(h)>(R if i==0 else R-128)or (R+h)%2 or not rmweight((R+h)//2,9,4)or not rmweight((R-h)//2,9,4):continue
     c=[int(j==i)for j in range(16)]+[0]*80
     c[16+5*i:21+5*i]=[L,L*L,v,e,h]
     c += [int(e==0),int(e==1),int(e==2),v*v,L*v,e*v,h*h,e*L]
     cols.append(c)
 return np.array(cols,dtype=np.int64).T,b
if __name__=='__main__':
 out=[];live=[];tot=0
 for line in open('astra-rank6-D83-radical.out'):
  a,b,c,_,*n=map(int,line.split());Y=[25]+[-7 if a>>(j-1)&1 else 5 if b>>(j-1)&1 else -3 if c>>(j-1)&1 else 1 for j in range(1,16)]
  for R,m,n1,n3,n5,k,O2 in odd(-1,6,83,True):
   t=(83,R,m,n1,n3,n5,k,O2);res=make(t,Y,n)
   if res is None:continue
   E,b2=res;tot+=1
   cert=cert_group(E,b2,16)if E.size else(None,-1)
   v=[t,a,b,c,cert[0]if cert else None]
   (out if cert else live).append(v)
  print('total',tot,'excluded',len(out),'live',len(live),flush=True)
 json.dump({'excluded':out,'live':live},open('astra-rank6-D83-radical-certs.json','w'))
