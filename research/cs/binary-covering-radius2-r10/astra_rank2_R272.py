from astra_rank_bounds_cap16_rmweights import rmweight
from astra_rank0_cap3_cert import certificate
from itertools import product
from collections import Counter
import numpy as np,json
from scipy.optimize import milp,Bounds,LinearConstraint
R=272;m=2;D=101;n7=3
# n7 spectrum row
from astra_rank_bounds_cap16_rmweights import odd
row=next(x for x in odd(-1,2,101,True)if x[0]==R)
_,_,n1,n3,n5,_,_=row
EL=(202*100+sum(4*t*(2*t*t-24)*n for t,n in [(1,n1),(-3,n3),(5,n5),(-7,3)]))//1024
def inv(V):
 n=len(V);r=[]
 for p in range(n):
  x=sum(v*(1-2*((p&u).bit_count()%2))for u,v in enumerate(V))
  if x%n:return None
  r.append(x//n)
 return r
certs=[];live=[];bad=Counter()
for rank in (2,3):
 for others in ([()] if rank==2 else product((1,-3,5),repeat=4)):
  Y=([25,-7,-7,-7]if rank==2 else [25,-7,-7,others[0],-7,others[1],others[2],others[3]])
  L=inv([4*t for t in Y]);T=inv([101]+[t*t-12 for t in Y[1:]])
  if L is None or T is None:bad['integral']+=1;continue
  L[0]-=m;n=1<<rank;S=[1,2,3]if rank==2 else [1,2,4]
  types=[];cols=[]
  for p in range(n):
   V=sum(1-2*((p&u).bit_count()%2)for u in S)
   for l in range(-1,4):
    for t in (0,1):
     h=32*l+4*(1+V)-64*t
     if abs(h)>R or (R+h)%2 or not rmweight((R+h)//2,9,3)or not rmweight((R-h)//2,9,3):continue
     types.append((p,l,t,V,h))
     cols.append([l*l,h,h*h,2*t*l,int(l==2)+6*int(l==3)]+[v if q==p else 0 for q in range(n)for v in (1,l,t)])
  b=[200-m*m,1024-R,1024*R-R*R,EL,18-int(m==2)-6*int(m==3)]
  for p in range(n):b += [1024//n-int(p==0),L[p],T[p]]
  slack=[0]*len(b);slack[4]=1;cols.append(slack)
  M=np.array(cols,dtype=np.int64).T;y=certificate(M,b)
  if y:
   bad['exact certificate']+=1;certs.append({'rank':rank,'others':others,'types':types,'y':y[0],'rhs':y[1],'b':b,'columns':cols})
  else:
   sc=np.maximum(1,np.max(abs(M),axis=1));q=milp(np.zeros(len(cols)),integrality=np.ones(len(cols)),bounds=Bounds(0,1023),constraints=[LinearConstraint(M/sc[:,None],b/sc,b/sc)],options={'time_limit':1})
   live.append((rank,others,q.status))
print('cases',bad,'live',len(live),live)
json.dump(certs,open('astra-rank2-R272-certs.json','w'))
