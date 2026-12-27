"""Couple the four points of each quadratic-transform support coset.
Pilot for R272, n7=3, rank(S)=2 or3. Exact integer Farkas certificates only.
"""
from astra_rank_bounds_cap16_rmweights import rmweight,odd
from astra_robust_farkas import cert_group
from itertools import product
from collections import Counter
import numpy as np,json,sys
from scipy.optimize import linprog
R=272;m=2;D=101;n7=3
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
def check(rank,others,U1,U2,neg):
 Y=([25,-7,-7,-7]if rank==2 else [25,-7,-7,others[0],-7,others[1],others[2],others[3]])
 L=inv([4*t for t in Y]);T=inv([101]+[t*t-12 for t in Y[1:]])
 if L is None or T is None:return 'integral',None
 n=1<<rank;S=[1,2,3]if rank==2 else [1,2,4]
 images=(0,U1,U2,U1^U2);image=set(images);reps=sorted({min(p^u for u in image)for p in range(n)})
 ncos=256//len(reps)
 types=[];cols=[]
 # groups: origin coset group plus ordinary evaluation quotient groups
 for group,p in enumerate([0]+reps):
  special=group==0
  for A in range(16):
   ac=A.bit_count()
   if special and ac-2*(A>>neg&1)!=m:continue
   pairs=[sum((A>>i&1)*(A>>(i^u)&1)for i in range(4))//2 for u in (1,2,3)]
   for Q in range(16):
    if special and Q&1:continue
    vec=[0]*(len(reps)+1+2*n+7);HH=[];LL=[];TT=[];VV=[]
    vec[group]=1;vec[-7]=ac;vec[-6]=Q.bit_count();vec[-5:-2]=[h-2*(Q>>u&1)*int(special) for h,u in zip(pairs,(1,2,3))]
    valid=True
    for u in range(4):
     a=(A>>u)&1;t=(Q>>u)&1;l=ac-2*(A>>(u^neg)&1);j=p^images[u]
     vec[len(reps)+1+2*j]+=l;vec[len(reps)+2+2*j]+=t
     if special and u==0:HH.append(R);LL.append(l);TT.append(t);VV.append(n7);continue
     V=sum(1-2*((j&v).bit_count()%2)for v in S)
     h=32*l+4*(1+V)-64*t
     if abs(h)>R or not rmweight((R+h)//2,9,3)or not rmweight((R-h)//2,9,3):valid=False;break
     vec[-2]+=h*h;vec[-1]+=2*t*l;HH.append(h);LL.append(l);TT.append(t);VV.append(V)
    if valid:
     for h in (1,2,3):
      aa=sum(HH[u]*HH[u^h]for u in range(4))
      bb=sum(HH[u]*LL[u^h]for u in range(4))
      cc=sum(HH[u]*2*TT[u^h]for u in range(4))
      if special:
       aa-=1024*HH[h];bb-=4*HH[h]-32*VV[h]+96;cc-= -22*HH[h]+96*VV[h]+224
      vec.extend([aa,bb,cc])
     cols.append(vec)
 if not cols:return 'empty',None
 b=[1]+[ncos-int(p==0)for p in reps]
 b += [v for p in range(n)for v in (L[p],T[p])]
 b += [50,101,1,1,1,1024*R-R*R,EL]+[0]*9
 # slack for 3 direction caps
 
 cols=sorted(set(tuple(c)for c in cols));E=np.array(cols,dtype=np.int64).T
 y=cert_group(E,b,len(reps)+1)
 if y:return 'cert',{'rank':rank,'others':others,'U1':U1,'U2':U2,'neg':neg,'columns':cols,'b':b,'y':y[0],'rhs':y[1]}
 return 'open',None
if __name__=='__main__':
 rank=int(sys.argv[1]);others=tuple(map(int,sys.argv[2:])) if rank==3 else ()
 bad=Counter();certs=[];live=[]
 for U1,U2 in product(range(1<<rank),repeat=2):
  for neg in (0,1,2,3):
   state,c=check(rank,others,U1,U2,neg);bad[state]+=1
   if c:certs.append(c)
   if state=='open':live.append((U1,U2,neg))
 print('rank',rank,others,bad,'live',live,flush=True)
 json.dump(certs,open('astra-R272-cosets-corr-robust-r'+str(rank)+'-'+'-'.join(map(str,others))+'.json','w'))
