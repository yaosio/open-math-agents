"""Observational profile census; not a theorem about arbitrary 100 codes."""
import numpy as np,json
from collections import Counter
from itertools import combinations
F=np.array([[(i//3**(6-j))%3 for j in range(7)] for i in range(2187)],dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
P=[list(map(int,l.split())) for l in open('/tmp/a373-new-near-parents.txt').read().splitlines()[1:]]
Q=json.load(open('/tmp/a373-new-near100.json'))
def stat(P):
 e=[];maxd=[];maxm=[];maxsat=[];T=[]
 for q in P:
  W=F[q];z=D[np.ix_(q,q)];d=(z==3);e.append(int(d.sum()//2));mx=int(d.sum(1).max());maxd.append(mx)
  roots=np.flatnonzero(d.sum(1)==mx);m=[];sat=[];t=0
  for i in roots:
   A=W[d[i]];B=W[i];p=np.stack([np.sum(A==(B+1)%3,axis=0),np.sum(A==(B+2)%3,axis=0)],axis=1)
   m.append(int(p.sum(1).max()));sat.append(int(np.sum(p==6)))
  maxm.append(max(m));maxsat.append(max(sat))
  S=set(q)
  # all-three words collinear over F3, weight-3 difference.
  for i,j in np.argwhere(np.triu(d,1)):
   w=(-W[i]-W[j])%3
   k=int(w@np.array([729,243,81,27,9,3,1]))
   if k in S:t+=1
  T.append(t//3)
 return dict(n=len(P),E3=[min(e),max(e)],degree_hist=dict(Counter(maxd)),maxcoord_hist=dict(Counter(maxm)),saturated_hist=dict(Counter(maxsat)),full_triples=[min(T),max(T)])
print('old',stat(P[:323]),flush=True);print('new',stat(P[323:]),flush=True)
dist=Counter();degree=[]
for q in Q:
 z=D[np.ix_(q,q)];p=np.argwhere(np.triu(z<3,1));assert len(p)==1;i,j=p[0];dist[int(z[i,j])]+=1
 degree.append((int((z[i]==3).sum()),int((z[j]==3).sum())))
print('near defect distance',dict(dist),'endpoint degree',min(min(d) for d in degree),max(max(d) for d in degree),flush=True)
