from hyperplane_split_lp import K
from math import comb,gcd
from itertools import product
from scipy.optimize import linprog
import numpy as np,json
A,B,E=19,29,39
V=[]
for p,q in product(range(1,10,2),repeat=2):
 if p+q>10:continue
 x=p if (p-A)%4==0 else -p;y=q if (q-B)%4==0 else -q
 V.append((x,y,x*y))
M=np.array([[1,x*x,y*y,x,y,z,int(abs(x+y)==4)] for x,y,z in V],dtype=np.int64).T
rows=[dict(k=[-1,0,0],row=[z*z for x,y,z in V],rhs=512*123-E*E)]
for i,j,k in product(range(A+1),range(B+1),range(E+1)):
 if i+j+k>12:continue
 rows.append(dict(k=[i,j,k],row=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z in V],rhs=comb(A,i)*comb(B,j)*comb(E,k)))
cases=[]
for qr in [0,192]:
 for a0,b0,e0 in product((0,1),(0,1),range(9) if qr==0 else (0,)):
  rhs=np.array([511,512*A-A*A,512*B-B*B,512*a0-A,512*b0-B,512*e0-E,qr],dtype=np.int64)
  for d in [2,3,4,5,6,8,10,12]:
   ids=[i for i,H in enumerate(rows) if sum(H['k'])<=d]
   G=np.array([rows[i]['row'] for i in ids],dtype=np.int64);h=np.array([rows[i]['rhs'] for i in ids],dtype=np.int64)
   ms=np.maximum(np.max(abs(M),axis=1),abs(rhs));gs=np.maximum(np.max(abs(G),axis=1),abs(h));ms[ms==0]=1;gs[gs==0]=1
   lp=linprog(np.zeros(len(V)),A_eq=M/ms[:,None],b_eq=rhs/ms,A_ub=G/gs[:,None],b_ub=h/gs,bounds=(0,None))
   if lp.status!=2:continue
   # Find exact Farkas: y(Mv-rhs)+z(Gv-h), z>=0; yM+zG>=0, y rhs+z h<0.
   # Scale rows for numerical conditioning, then recover via rounding and exact constant correction.
   A0=np.column_stack([M.T,G.T]);bb=np.r_[rhs,h]
   S=np.r_[ms,gs]
   D=linprog(np.zeros(len(bb)),A_ub=np.vstack([-A0/S,bb/S]),b_ub=[0]*len(V)+[-1],bounds=[(None,None)]*len(M)+[(0,None)]*len(G))
   if not D.success: print('dual failed',qr,a0,b0,e0,d);break
   y=[round(float(x/s)*10**12) for x,s in zip(D.x,S)]
   y[len(M):]=[max(0,x) for x in y[len(M):]]
   err=min(sum(int(x)*z for x,z in zip(row,y)) for row in A0.tolist())
   if err<0:y[0]-=err
   gg=0
   for x in y:gg=gcd(gg,x)
   y=[x//gg for x in y]
   margin=sum(int(x)*z for x,z in zip(bb.tolist(),y))
   ok=margin<0 and all(sum(int(x)*z for x,z in zip(row,y))>=0 for row in A0.tolist()) and all(z>=0 for z in y[len(M):])
   if ok:
    cert=dict(qrank=qr,a0=a0,b0=b0,e0=e0,eq=y[:len(M)],ineq=[dict(k=rows[i]['k'],mult=z) for i,z in zip(ids,y[len(M):]) if z],margin=margin)
    cases.append(cert)
    print(qr,a0,b0,e0,'degree',d,'nonzero inequalities',len(cert['ineq']), 'margin',margin,flush=True)
   else: print('unverified',qr,a0,b0,e0,d,margin)
   break
  else: print('no refutation',qr,a0,b0,e0,flush=True)
json.dump(cases,open('split19-qrank-cert.json','w'),indent=1)
print('verified',len(cases),'of40')
