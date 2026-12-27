"""Rank-two zero-XOR cap-three local inversion using L=2 A*b_q.
Exact integer Farkas certificate if LP infeasible (floats only propose certificate).
"""
from astra_rank_bounds_cap16_rmweights import odd,rmweight as weak_rmweight
def rmweight(w,n,degree):
 if not weak_rmweight(w,n,degree):return False
 w=min(w,2**n-w);m=2**(n-degree)
 if 0<w<2*m:return 2*m-w>=2**(n-degree+1-max(min(n-degree,degree),(n-degree+2)//2))
 return True
from astra_rank0_cap3_cert import certificate
import numpy as np,json
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
for D in range(2,102,3):
 for R,m,n1,n3,n5,n7,O2 in odd(-1,2,D,True):
  if R!=256:continue
  # L Fourier =4Y, Y=t*(-1)^q; values t_abs=1,3,5,7 => Y=1,-3,5,-7.
  ty=[(1,n1),(-3,n3),(5,n5),(-7,n7)]
  elnum=202*100+sum(4*t*(2*t*t-24)*n for t,n in ty)
  if elnum%1024:
   print('integrality',D,R,n7,m,elnum);continue
  EL=elnum//1024
  types=[]
  for j in range(n7+1):
   V=n7-2*j
   if j%2:continue
   for L in range(-1,4):
    for e in (0,1,2):
     h=32*L+4*(1+V)-32*e
     if abs(h)>R or (R+h)%2 or not rmweight((R+h)//2,9,3) or not rmweight((R-h)//2,9,3):continue
     types.append((L,e,V,h))
  cols=[]
  for L,e,V,h in types:
   cols.append([1,L,L*L,int(e==0),int(e==1),int(e==2),V,V*V,L*V,e*V,h,h*h,e*L,int(L==2)+6*int(L==3)])
  b=[1023,100-m,200-m*m,821+D,202-2*D,D,-n7,1024*n7-n7*n7,-28*n7-m*n7,74*n7,1024-R,1024*R-R*R,EL,18-int(m==2)-6*int(m==3)]
  for i,code in enumerate(json.load(open('astra-S7-even-codes.json'))):
   CC=[c.copy()for c in cols];bb=b.copy();C=code['C'];n=1024//len(C)
   for j in (0,2,4,6):
    for c,t in zip(CC,types):c.append(int(t[2]==7-2*j))
    bb.append(n*sum(x.bit_count()==j for x in C)-int(j==0))
   slack=[0]*len(bb);slack[13]=1;CC.append(slack)
   E=np.array(CC,dtype=np.int64).T
   cert=certificate(E,bb)
   print(D,R,n7,m,i,'CERT'if cert else 'open',cert[1]if cert else '',flush=True)
   if cert:json.dump({'code':i,'D':D,'R':R,'n7':n7,'m':m,'types':types,'y':cert[0],'rhs':cert[1],'b':bb,'columns':CC},open(f'astra-rank2-R256-cert-c{i}.json','w'))
