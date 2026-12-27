import numpy as np
from itertools import product,combinations
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from math import comb
def profiles():
 for a in range(1,18):
  for b in range(a,(50-a)//2+1):
   c=50-a-b;S=a*b+a*c+b*c-821
   if S>=0:yield (a,b,c),S
def run(sz,S):
 x,y,z=sz
 # simultaneous negation leaves all even total moments unchanged.
 V=[]
 for a,b,c in product(*(range(-v,v+1,2) for v in sz)):
  if (a,b,c)<(-a,-b,-c):continue
  A=a+b+c
  if abs(A)>16:continue
  Q=2*A*A-a*a-b*b-c*c
  if abs(Q-46)>2*S or (Q-46-2*S)%4:continue
  V.append((a,b,c))
 if not V:print(sz,S,'NO pointwise');return
 X=np.array(V,dtype=np.int64).T
 er=[];eb=[];ur=[];ub=[]
 er.append(np.ones(len(V),dtype=np.int64));eb.append(1023)
 for i in range(3):
  er.append(X[i]**2);eb.append(1024*sz[i]-sz[i]**2)
 for i,j in combinations(range(3),2):
  er.append(X[i]*X[j]);eb.append(-sz[i]*sz[j])
  er.append(X[i]**2*X[j]**2);eb.append(1024*sz[i]*sz[j]-sz[i]**2*sz[j]**2)
  for p,q in [(i,j),(j,i)]:
   er.append(X[p]**3*X[q]);eb.append(-sz[p]**3*sz[q])
 for i in range(3):
  j,k=[p for p in range(3) if p!=i]
  er.append(X[i]**2*X[j]*X[k]);eb.append(-sz[i]**2*sz[j]*sz[k])
 r=(2*X.sum(axis=0)**2-(X**2).sum(axis=0)-46)//2
 er.append(r);eb.append(-S)
 # sum of squares of residual weights at most via cap11 (r_d<=9)
 cap=(S//9)*81+(S%9)**2
 ur.append(r*r);ub.append(1024*cap-S*S)
 ur.append(-r*r);ub.append(-(1024*S-S*S))
 # each part's fourth moment lower bound from m>=2
 for i in range(3):
  ur.append(-X[i]**4);ub.append(-(1024*(sz[i]**2+8*comb(sz[i],2))-sz[i]**4))
 A=np.asarray(er,float);B=np.asarray(eb,float);G=np.asarray(ur,float);H=np.asarray(ub,float)
 sc=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(B)));sg=np.maximum(1,np.maximum(np.max(abs(G),axis=1),abs(H)))
 l=linprog(np.zeros(len(V)),A_eq=A/sc[:,None],b_eq=B/sc,A_ub=G/sg[:,None],b_ub=H/sg,bounds=(0,None),method='highs')
 print(sz,S,'types',len(V),'LP',l.status,l.message,flush=True)
 if l.success:
  m=milp(np.zeros(len(V)),integrality=np.ones(len(V)),bounds=Bounds(0,1023),constraints=[LinearConstraint(A/sc[:,None],B/sc,B/sc),LinearConstraint(G/sg[:,None],-np.inf,H/sg)],options={'time_limit':8})
  if m.x is not None:
   w=np.rint(m.x).astype(np.int64);valid=np.array_equal(np.asarray(er,dtype=np.int64)@w,np.asarray(eb,dtype=np.int64)) and np.all(np.asarray(ur,dtype=np.int64)@w<=np.asarray(ub,dtype=np.int64));print('integer',valid,flush=True)
  else:print('integer',m.status,m.message,flush=True)
if __name__=='__main__':
 for sz,S in profiles():run(sz,S)
