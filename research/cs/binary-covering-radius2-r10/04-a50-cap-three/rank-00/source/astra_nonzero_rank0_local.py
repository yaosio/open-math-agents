from astra_rank_bounds_cap16_rmweights import odd,rmweight,even
from astra_robust_farkas import cert_group
import numpy as np,json
def make(d,D,t):
 R,m,n1,n3,n5,k,O2=t
 if m not in (0,1,2):return
 P=202+2*D; C=O2//2-P
 if O2%2 or C<0 or C%2:return
 from collections import Counter
 ac=Counter({0:512-(50-(d+1)),1:48-2*d,2:d+1});ac[m]-=1
 ec=Counter({0:821+D+1,1:202-2*D,2:D}) # include origin e0=0, total1024
 ec[0]-=1;ec[d]-=1
 assert sum(ac.values())==511 and sum(ec.values())==1022
 ae,rem=divmod(202*50+sum(2*y*(2*y*y-24)*n for y,n in zip((1,-3,5,-7),(n1,n3,n5,k))),512)
 if rem:return
 b=[511]+[ac[i]for i in range(3)]+[ec[i]for i in range(3)]+[202-d,O2//2-d*d,-k,512*k-k*k,-14*k-m*k,74*k-d*k,512-R,512*R-R*R,ae-m*d]
 cols=[]
 for A in range(3):
  for e0 in range(3):
   for e1 in range(e0,3):
    e=e0+e1
    for V in range(-k,k+1,2):
     H=32*A+4*(1+V)-16*e
     if abs(H)>R or (R+H)%2 or not all(rmweight((R+s*H)//2,8,3)for s in(-1,1)):continue
     cols.append([1]+[int(A==j)for j in range(3)]+[int(e0==j)+int(e1==j)for j in range(3)]+[e,e*e,V,V*V,A*V,e*V,H,H*H,A*e])
 return np.array(cols,dtype=np.int64).T,b
if __name__=='__main__':
 out=[];live=[];cnt=0
 for d in range(3):
  for D in range(2,102,3):
   for t in odd(d,0,D,True):
    x=make(d,D,t)
    if x is None:continue
    E,b=x;cnt+=1;y=cert_group(E,b,1)if E.size else(None,-1)
    (out if y else live).append([d,D,t,y[0]if y else None])
  print(d,cnt,len(out),len(live),flush=True)
 json.dump({'excluded':out,'live':live},open('astra-nonzero-rank0-local.json','w'))
