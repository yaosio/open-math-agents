"""Small bounded MILP on the lower-order difference-lift circulation.
Discovery only; floating solver failures are not impossibility certificates.
"""
from agent_difference_presolve import *
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np,time
def graph(k,lo,hi):
 O=(0,)*k;Q=[O];G={};seen={O};rev=defaultdict(set)
 for H in Q:
  E=[]
  for a in range(k):
   T=tuple(H[b]+int(a==b)-int(a==0)for b in range(k))
   if not all(lo[a][b]<=T[a]-T[b]<=hi[a][b]for a in range(k)for b in range(k)):continue
   E.append((a,T));rev[T].add(H)
   if T not in seen:seen.add(T);Q.append(T)
  G[H]=E
 back={O};Q=[O]
 for H in Q:
  for T in rev[H]:
   if T not in back:back.add(T);Q.append(T)
 V=set();E=[]
 for H in Q:
  for a,X in G[H]:
   if X not in back:continue
   for b,Y in G[X]:
    if Y not in back:continue
    for c,Z in G[Y]:
     if Z not in back:continue
     s=(H,a,b);t=(X,b,c);V.update([s,t]);E.append((s,t,((b-a)%k)*k+(c-b)%k))
 return len(Q),V,E
def solve(k,v,cap=8):
 lo,hi=bounds(v,k);h,V,E=graph(k,lo,hi);V={x:i for i,x in enumerate(sorted(V))};m=len(E);n=len(V)+k*k
 rows=[];cols=[];data=[]
 for i,(s,t,l) in enumerate(E):
  rows.extend((V[s],V[t],len(V)+l));cols.extend((i,i,i));data.extend((1,-1,1))
 A=coo_matrix((data,(rows,cols)),shape=(n,m)).tocsc()
 b=np.asarray([0]*len(V)+[1]*(k*k));t=time.monotonic()
 result=milp(np.zeros(m),integrality=np.ones(m),bounds=Bounds(0,1),
   constraints=LinearConstraint(A,b,b),options={'time_limit':cap})
 print(k,h,len(V),m,result.status,result.message,'seconds',round(time.monotonic()-t,3),flush=True)
 if result.x is None:return
 chosen=[e for e,x in zip(E,result.x)if x>0.5];assert len(chosen)==k*k
 assert Counter(s for s,t,l in chosen)==Counter(t for s,t,l in chosen)
 assert {l for s,t,l in chosen}==set(range(k*k))
 G=defaultdict(set)
 for s,t,l in chosen:G[s].add(t)
 O=(0,)*k;start=(O,0,0)
 if start not in G:print('no pure0 anchor');return
 seen={start};Q=[start]
 for s in Q:
  for t in G[s]:
   if t not in seen:seen.add(t);Q.append(t)
 print('selected connected component edges',sum(s in seen for s,t,l in chosen),'of',len(chosen),flush=True)
if __name__=='__main__':
 import sys
 for k in map(int,sys.argv[1:] or [5,6,7]):
  v=[0]+[k]*((k-1)//2)+([3*k//2]if k%2==0 else[])+[2*k]*((k-1)//2)
  solve(k,v)
