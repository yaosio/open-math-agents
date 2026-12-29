"""Global LP lower bound on number of deletions from known99 seeds to reach ANY 100-code.
Candidate literal x, old deletion d. All conditional clique constraints valid.
"""
from shell_augment import readw
from itertools import product
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np,json,time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
F=list(product(range(3),repeat=7))
def ball(w):
 yield w
 for j in range(7):
  for a in range(3):
   if a!=w[j]:yield w[:j]+(a,)+w[j+1:]
def build(W):
 old=[tuple(w) for w in W];S=set(old);V=[w for w in F if w not in S];n=len(V);m=len(W);N=n+m;rows=[];rhs=[]
 def add(a,b):rows.append(a);rhs.append(b)
 U=np.array(V);A=np.array(old);D=np.count_nonzero(U[:,None]!=A[None,:],axis=2);block=[set(np.flatnonzero(row<3).tolist()) for row in D];G=defaultdict(list);BO={}
 for i,w in enumerate(V):
  for j in block[i]:add({i:1,n+j:-1},0)
  for z in ball(w):G[z].append(i)
 for j,w in enumerate(old):
  for z in ball(w):assert z not in BO;BO[z]=j
 for z,q in G.items():
  a={i:1 for i in q};b=1
  if z in BO:a[n+BO[z]]=-1;b=0
  add(a,b)
  by=defaultdict(list)
  for i in q:
   for j in block[i]:by[j].append(i)
  for j,p in by.items():
   if len(p)<2 or (z in BO and BO[z]==j):continue
   add({**{i:1 for i in p},n+j:-1},0)
 for j in range(m):
  q=np.flatnonzero(D[:,j]<3).tolist();add({**{i:1 for i in q},n+j:-7},0)
 # All symbol slices and 2-/3-coordinate slices obey shortening caps.
 for k,cap in ((1,38),(2,18),(3,9)):
  from itertools import combinations
  for cc in combinations(range(7),k):
   G=defaultdict(dict);cnt=defaultdict(int)
   for i,w in enumerate(V):G[tuple(w[j] for j in cc)][i]=1
   for i,w in enumerate(old):q=tuple(w[j] for j in cc);G[q][n+i]=-1;cnt[q]+=1
   for q,a in G.items():
    add(a,cap-cnt[q])
    if k==1:add({i:-v for i,v in a.items()},cnt[q]-24)
 # sparse matrices
 ii=[];jj=[];vv=[]
 for i,r in enumerate(rows):
  for j,v in r.items():ii.append(i);jj.append(j);vv.append(v)
 mat=csr_matrix((vv,(ii,jj)),shape=(len(rows),N));eq=np.array([1]*n+[-1]*m);c=np.array([0]*n+[1]*m)
 return mat,rhs,eq,c,rows
def audit(r,A,b,eq,c,rows):
 s=1000000;y=[min(0,round(float(x)*s)) for x in r.ineqlin.marginals];e=round(float(r.eqlin.marginals[0])*s);coef=[e*int(v) for v in eq]
 for v,a in zip(y,rows):
  if v:
   for i,x in a.items():coef[i]+=v*x
 upper=[min(0,int(x)*s-a) for x,a in zip(c,coef)];assert all(a+u<=int(x)*s for a,u,x in zip(coef,upper,c))
 return Q(sum(v*z for v,z in zip(y,b))+e+sum(upper),s)
if __name__=='__main__':
 for name,W,deg in readw():
  t=time.monotonic();A,b,eq,c,rows=build(W);print(name,'rows',len(rows),'vars',len(c),flush=True);r=linprog(c,A_ub=A,b_ub=b,A_eq=[eq],b_eq=[1],bounds=[(0,1)]*len(c),method='highs-ipm',options={'time_limit':30})
  if r.success:lb=audit(r,A,b,eq,c,rows);print('exact lower bound deletion count',lb,float(lb),'integer',(lb.numerator+lb.denominator-1)//lb.denominator,'seconds',time.monotonic()-t,flush=True)
  else:print(r.status,r.message,flush=True)
