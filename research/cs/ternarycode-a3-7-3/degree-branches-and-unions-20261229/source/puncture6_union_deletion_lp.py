"""Exact dual-verified deletion lower bounds on proposed 6D support unions.
Constraints: D1 pair, radius-one cap3, coordinate section Singleton and
known exact A3(6,3)=38, A3(5,3)=18 (Brouwer table); 100 total => each
single coordinate symbol count>=24. LP is necessary only.
"""
import sys,time,json
from itertools import combinations,product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
F=np.array(list(product(range(3),repeat=6)),dtype=np.int8);D=np.count_nonzero(F[:,None]!=F[None,:,:],axis=-1)
L=[list(map(int,l.split())) for l in open(sys.argv[1])]
R=[];st=time.monotonic()
for id,a in enumerate(L):
 U=sorted(a[5:]);n=len(U);rows=[];rhs=[];seen=set()
 def add(q,c):
  q=tuple(sorted(q));k=len(q)-c
  if k<=0 or (q,k) in seen:return
  seen.add((q,k));rows.append(q);rhs.append(k)
 for i,x in enumerate(U):
  for j in np.flatnonzero(D[x,U[:i]]==1):add([i,int(j)],1)
 for x in range(len(F)):add(np.flatnonzero(D[x,U]<=1),3)
 for k,cap in ((1,38),(2,18),(3,9),(4,3)):
  for cc in combinations(range(6),k):
   groups={}
   for i,x in enumerate(U):groups.setdefault(tuple(F[x,list(cc)]),[]).append(i)
   for q in groups.values():
    add(q,cap)
    if k==1:add(set(range(n))-set(q),76)
 rr=[];jj=[]
 for i,q in enumerate(rows):rr.extend([i]*len(q));jj.extend(q)
 A=csr_matrix((np.ones(len(rr)),(rr,jj)),shape=(len(rows),n))
 r=linprog(np.ones(n),A_ub=-A,b_ub=-np.array(rhs),bounds=(0,None),method='highs')
 if not r.success:print('lp status',id,r.status,flush=True);continue
 scale=10**6;w=np.maximum(0,np.floor(-r.ineqlin.marginals*scale+1e-7)).astype(np.int64)
 coeff=np.asarray(A.T@w,dtype=np.int64).ravel();mx=int(coeff.max())
 if mx>scale:w=w*scale//mx
 assert max(A.T@w)<=scale
 lb=int(np.dot(w,np.array(rhs)));excluded=lb>(n-100)*scale
 R.append(dict(id=id,n=n,constraints=len(rows),lower_num=lb,scale=scale,excluded=excluded))
 if excluded:R[-1]["dual"]=[[int(i),int(v)] for i,v in enumerate(w) if v];print('EXCLUDED',id,'n',n,'deletion lower',lb/scale,'budget',n-100,flush=True)
 if id%20==19:print('cases',id+1,'excluded',sum(x['excluded'] for x in R),'sec',time.monotonic()-st,flush=True)
json.dump(R,open(sys.argv[1]+'.lp.json','w'))
print('END cases',len(R),'excluded',sum(x['excluded'] for x in R),'sec',time.monotonic()-st,flush=True)
