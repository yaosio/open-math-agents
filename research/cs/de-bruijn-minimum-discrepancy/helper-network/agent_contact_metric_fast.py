"""Find an integer common metric whose height-compatible splice graph connects.
Known W is fixed. A contact is a shared (n-1)-context at two translated
cycles with equal relative prefix vectors. Binary selectors imply the
linear equalities; all cut constraints force a connected selected contact graph.
Floating solver is discovery only. verify() checks every exact condition.
"""
import json,itertools,sys,time
from collections import defaultdict,Counter
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from agent_difference_lift import verify
def solve(W,k,n=3,cap=5):
 L=len(W);C=[0]*k;P=[];ctx=defaultdict(list);lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
 for t,x in enumerate(W):
  P.append(C[:])
  for j in range(k):ctx[tuple((W[(t+i)%L]+j)%k for i in range(n-1))].append((j,t))
  C[x]+=1
  for a in range(k):
   for b in range(k):
    lo[a][b]=min(lo[a][b],C[a]-C[b]);hi[a][b]=max(hi[a][b],C[a]-C[b])
 assert len(set(C))==1
 terms=[];loR=[];hiR=[]
 def add(row,l,u):
  sparse=Counter()
  for i,c in row:sparse[i]+=c
  terms.append({i:c for i,c in sparse.items()if c});loR.append(l);hiR.append(u)
 def idx(i,j):return i*k+j
 for a in range(k):
  add([(idx(a,a),1)],0,0)
  for b in range(a+1,k): add([(idx(a,b),1),(idx(b,a),1)],n,n)
 for a,b,c in itertools.product(range(k),repeat=3):
  if len({a,b,c})==3:add([(idx(a,c),1),(idx(a,b),-1),(idx(b,c),-1)],-np.inf,0)
 for j,a,b in itertools.product(range(k),repeat=3):
  if a==b:continue
  add([(idx(a,b),1),(idx(j,a),1),(idx(j,b),-1)],-lo[(a-j)%k][(b-j)%k],n-hi[(a-j)%k][(b-j)%k])
 contacts=[]
 for occurrences in ctx.values():
  for (j,t),(h,s) in itertools.combinations(occurrences,2):
   if j==h:continue
   if P[t][0]-P[t][(h-j)%k]-P[s][(j-h)%k]+P[s][0]!=n:continue
   eqs=[];valid=True
   for a in range(k):
    if a in (j,h):continue
    T=P[s][(a-h)%k]-P[s][(j-h)%k]-P[t][(a-j)%k]+P[t][0]
    for z,x,y in ((h,j,a),(j,a,h),(a,h,j)):
     if not -lo[(x-z)%k][(y-z)%k]<=T<=n-hi[(x-z)%k][(y-z)%k]:valid=False
     if not -lo[(y-z)%k][(x-z)%k]<=n-T<=n-hi[(y-z)%k][(x-z)%k]:valid=False
    if not valid:break
   if not valid:continue
   for a in range(1,k):
    # relative-height equality G_j(t,a)-G_j(t,0)=G_h(s,a)-G_h(s,0)
    row=Counter()
    for i,c in [(idx(j,a),1),(idx(j,0),-1),(idx(h,a),-1),(idx(h,0),1)]:
      if i//k!=i%k:row[i]+=c
    delta=P[s][(a-h)%k]-P[s][-h%k]-P[t][(a-j)%k]+P[t][-j%k]
    # simple necessary interval, ignoring complement
    lower=n*sum(min(0,c)for c in row.values());upper=n*sum(max(0,c)for c in row.values())
    if not lower<=delta<=upper:valid=False;break
    eqs.append((list(row.items()),delta,lower,upper))
   if not valid:continue
   i=k*k+len(contacts);contacts.append((j,h))
   for row,delta,lower,upper in eqs:
    add(row+[(i,upper-delta)],-np.inf,upper)
    add(row+[(i,lower-delta)],lower,np.inf)
 # Every cut separating at least one translate from 0 has a selected contact.
 for mask in range(1,1<<(k-1)):
  cut=mask<<1
  e=[(k*k+i,1)for i,(j,h)in enumerate(contacts)if ((cut>>j)&1)!=((cut>>h)&1)]
  if not e:return {'status':'missing possible contact cut','contacts':len(contacts)}
  add(e,1,np.inf)
 rows=[];cols=[];vals=[]
 for i,row in enumerate(terms):
  for j,x in row.items():rows.append(i);cols.append(j);vals.append(x)
 nv=k*k+len(contacts);A=coo_matrix((vals,(rows,cols)),shape=(len(terms),nv)).tocsc()
 t0=time.monotonic()
 r=milp(np.zeros(nv),integrality=np.ones(nv),bounds=Bounds(0,[n]*(k*k)+[1]*len(contacts)),constraints=LinearConstraint(A,loR,hiR),options={'time_limit':cap})
 result={'status':r.status,'contacts':len(contacts),'elapsed':time.monotonic()-t0}
 if r.x is not None:
  d=np.rint(r.x[:k*k]).astype(int).reshape(k,k).tolist();ok,ct,S=verify(W,k,n,d);assert ok
  result.update(d=d,S=S,ct=ct)
 return result
if __name__=='__main__':
 import ast
 out=[]
 for line in open('difference_reach_pilot.log'):
  if line.startswith('W '):
   W=ast.literal_eval(line[2:line.index(' integer metric')])
   if any(x['W']==W for x in out):continue
   r=solve(W,6);print('case',len(out),{k:v for k,v in r.items()if k not in ('d','S','ct')},flush=True)
   out.append({'W':W,**r})
 json.dump(out,open('contact-metric-6.json','w'),separators=(',',':'))
