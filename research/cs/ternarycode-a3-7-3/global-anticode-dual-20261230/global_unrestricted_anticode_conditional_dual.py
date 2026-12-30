"""Globally valid conditional LP rank cover from all radius-one balls and
two-coordinate planes (every row is a Hamming diameter-2 clique).
A compatible chosen set S forces every other selected word outside its
closed conflict union, except S themselves. Reoptimize the fractional
clique-cover dual over those allowed vertices. A rational bound <100
plus exact covered deficits certifies S unconditionally in F3^7.
No symmetry, fixed anchor or seed assumptions remain in the proof.
"""
import itertools as I,sys,json,random,time
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
W=list(I.product(range(3),repeat=7));N=len(W);ix={w:i for i,w in enumerate(W)};ALL=(1<<N)-1
def shell(w,k):
 for J in I.combinations(range(7),k):
  for a in I.product(*[[v for v in range(3) if v!=w[j]] for j in J]):
   z=list(w)
   for j,v in zip(J,a):z[j]=v
   yield ix[tuple(z)]
K=[sum(1<<j for j in I.chain(shell(w,1),shell(w,2))) for w in W]
rows=[[i,*shell(w,1)] for i,w in enumerate(W)]
for J in I.combinations(range(7),2):
 T=[i for i in range(7) if i not in J]
 for a in I.product(range(3),repeat=5):
  q=[];w=[0]*7
  for t,v in zip(T,a):w[t]=v
  for v in I.product(range(3),repeat=2):
   for j,x in zip(J,v):w[j]=x
   q.append(ix[tuple(w)])
  rows.append(q)
ri=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);ci=np.concatenate(rows);M=coo_matrix((np.ones(len(ri),dtype=np.int64),(ri,ci)),shape=(len(rows),N)).tocsr()
b=np.ones(len(rows),dtype=np.int64)
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
def blocked(S):
 q=0
 for i in S:q|=K[i]
 return q
def du(S):
 B=blocked(S);V=list(bits(ALL&~B));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr))
 z=linprog(-np.ones(len(V)),A_ub=A[active],b_ub=b[active],bounds=(0,None),method='highs',options={'time_limit':4.0})
 if not z.success:return None
 scale=1000000;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(v.sum())
 if u>=100*scale:return None
 full=np.zeros(len(rows),np.int64);full[active]=v;cover=M.T@full;assert np.all(cover[V]>=scale)
 low=sum(1<<int(i) for i in np.flatnonzero(cover<scale));assert not (low&~B)
 T=list(S)
 for i in list(T):
  q=[v for v in T if v!=i]
  if not(low&~blocked(q)):T=q
 return dict(words=T,scale=scale,upper=u,dual=[(int(i),int(full[i])) for i in np.flatnonzero(full)],deficient=list(bits(low)),allowed=len(V))
def main():
 rng=random.Random(193);out=[];j=0
 for path in sys.argv[3:]:
  S=list(map(int,Path(path).read_text().split()))
  Q=[]
  for w in S:
   if all(not(K[w]>>v&1) for v in Q):Q.append(w)
  assert len(Q)>=96
  for k in range(2):
   j+=1;S=rng.sample(Q,60);r=du(S)
   if r is None:print('sample',j,'initial60 not excluded',flush=True);continue
   todo=list(S);rng.shuffle(todo);S=r['words'];n=1
   for w in todo:
    if w not in S:continue
    n+=1;t=du([v for v in S if v!=w])
    if t:r=t;S=t['words']
   print('sample',j,'60->',len(S),'upper',r['upper']/r['scale'],'deficient',len(r['deficient']),'trials',n,flush=True)
   out.append(r);Path(sys.argv[2]).write_text(json.dumps(out))
 print('END',len(out),flush=True)
if __name__=='__main__':main()
