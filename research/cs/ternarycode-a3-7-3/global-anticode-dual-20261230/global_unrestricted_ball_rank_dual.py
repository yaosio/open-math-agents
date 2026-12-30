"""Strengthen global anticode LP by weighted closed radius-two rank rows.
For codeword neighbors of y of weight2 relative to y, each coordinate
is incident at most twice (different nonzero symbols), hence <=7 words.
If a weight1 neighbor exists, it excludes all weight2 neighbors incident
to its coordinate, so <=6 weight2 plus 1. If y selected, no neighbor
allowed. Therefore 7*x_y + sum_{d=1,2}x_w <=7 unconditionally.
"""
import sys,json,random
from pathlib import Path
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from global_unrestricted_anticode_conditional_dual import W,N,K,ALL,bits,blocked,rows
Q=[list(q) for q in rows];C=[[1]*len(q) for q in Q];b=[1]*len(Q)
for y in range(N):
 v=list(bits(K[y]));Q.append([y,*v]);C.append([7]+[1]*len(v));b.append(7)
ri=np.repeat(np.arange(len(Q)),[len(q) for q in Q]);ci=np.concatenate(Q);coeff=np.concatenate(C)
M=coo_matrix((coeff,(ri,ci)),shape=(len(Q),N)).tocsr();b=np.array(b,np.int64)
def du(S):
 B=blocked(S);V=list(bits(ALL&~B));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr))
 z=linprog(-np.ones(len(V)),A_ub=A[active],b_ub=b[active],bounds=(0,None),method='highs',options={'time_limit':5.0})
 if not z.success:return None
 scale=1000000;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(v@b[active])
 if u>=100*scale:return None
 full=np.zeros(len(Q),np.int64);full[active]=v;cover=M.T@full;assert np.all(cover[V]>=scale)
 low=sum(1<<int(i) for i in np.flatnonzero(cover<scale));assert not(low&~B)
 T=list(S)
 for i in list(T):
  q=[v for v in T if v!=i]
  if not(low&~blocked(q)):T=q
 return dict(words=T,scale=scale,upper=u,dual=[(int(i),int(full[i])) for i in np.flatnonzero(full)],deficient=list(bits(low)),allowed=len(V),ball_rows=sum(full[len(rows):]>0).item())
F=json.load(open(sys.argv[1]));rng=random.Random(893);out=[]
for j,r in enumerate(F):
 S=r['words'];old=len(S);t=du(S)
 if t is None:print(j,'unexpected missing dual',flush=True);continue
 todo=list(S);rng.shuffle(todo);S=t['words'];n=1
 for w in todo:
  if w not in S:continue
  n+=1;z=du([v for v in S if v!=w])
  if z:t=z;S=z['words']
 out.append(t);print(j,old,'->',len(S),'bound',t['upper']/t['scale'],'ball rows',t['ball_rows'],'trials',n,flush=True)
 Path(sys.argv[2]).write_text(json.dumps(out))
