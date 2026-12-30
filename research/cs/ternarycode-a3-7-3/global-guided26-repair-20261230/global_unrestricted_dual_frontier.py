"""Choose constructive exact residual branches adjacent to proved global
forbidden patterns, dropping high-dual-impact words while keeping
compatible fixed words. A fractional LP upper >=100 is NOT existence,
only prioritizes promising branches for a positive witness.
"""
import sys,json,itertools as I
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from global_unrestricted_anticode_conditional_dual import W,N,K,ALL,bits,blocked,rows,M,b
R=json.load(open(sys.argv[1]));out=[]
for j,r in enumerate(R):
 S=r['words'];c=[0]*N
 for i,v in r['dual']:
  for w in rows[i]:c[w]+=v
 deficit=[max(0,r['scale']-v) for v in c];B=blocked(S);cand=[]
 for T in I.combinations(S,2):
  Q=[w for w in S if w not in T];new=B&~blocked(Q);score=sum(deficit[w] for w in bits(new));cand.append((score,new.bit_count(),T,Q))
 for score,n,T,Q in sorted(cand,reverse=True)[:4]:
  F=list(bits(ALL&~blocked(Q)));A=M[:,F];active=np.flatnonzero(np.diff(A.indptr))
  s=linprog(-np.ones(len(F)),A_ub=A[active],b_ub=b[active],bounds=(0,None),method='highs',options={'time_limit':4.0})
  if not s.success:continue
  cap=-float(s.fun);P=[w for w in F if w not in Q];out.append(dict(core=j,removed=T,fixed=Q,pool=P,upper=cap,need=100-len(Q),newly_allowed=n,dual_delta=score))
  print(j,'fixed',len(Q),'pool',len(P),'LP upper',round(cap,5),'removed',T,flush=True)
Path(sys.argv[2]).write_text(json.dumps(out))
