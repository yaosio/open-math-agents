"""Numerical search for a potential on two-colored pointer paths, not a proof."""
import numpy as np
from scipy.optimize import linprog
from collections import Counter
import sys
def main(N,start,block):
 p=[0]*(N+1);c=p.copy();r=0;rows=[Counter()];marks=[0]
 def M(x,u):
  if not x:return u
  a,b=p[x],c[x];p[x]=u;c[x]=M(a,0);return M(b,x)
 for n in range(1,N+1):
  r=M(r,n);marks.append(int(c[r]==0));co=Counter()
  pi=[0]*(n+1);ci=[0]*(n+1)
  for x in range(1,n+1):
   if p[x]:pi[p[x]]=x
   if c[x]:ci[c[x]]=x
  for x in range(1,n+1):
   flag=(bool(p[x]),bool(c[x]),bool(pi[x]),bool(ci[x]))
   co['flag',flag]+=1
   if p[x]:co['p-edge',flag,(bool(p[p[x]]),bool(c[p[x]]),bool(pi[p[x]]),bool(ci[p[x]]))]+=1
   if c[x]:co['c-edge',flag,(bool(p[c[x]]),bool(c[c[x]]),bool(pi[c[x]]),bool(ci[c[x]]))]+=1
  for v,u,inv in [(p,c,pi),(c,p,ci)]:
   k=0 if v is p else 1
   for x in range(1,n+1):
    if inv[x]:continue
    j=x;l=0;branches=0;headflag=bool(u[x]);internal=0
    while j:
     l+=1;branches+=bool(u[j]);internal+=bool(u[j]) and bool(v[j]);endflag=bool(u[j]);j=v[j]
    co[k,'path-len',min(l,10)]+=1
    co[k,'path-branches',min(l,6),min(branches,6)]+=1
    co[k,'path-flags',min(l,6),headflag,endflag]+=1
    if x==r:co[k,'root-len',min(l,15)]+=1;co[k,'root-path-branches',min(branches,8)]+=1
  rows.append(co)
 keys=sorted(set().union(*(r.keys()for r in rows)),key=str);A=np.array([[q[k]for k in keys]for q in rows],float)
 S=np.arange(N+1)-3*np.cumsum(marks)
 print('N',N,'start',start,'block',block,'features',len(keys),flush=True)
 D=A[start+block:]-A[start:N-block+1];B=S[start+block:]-S[start:N-block+1]
 # all starting residues need Q<= slack on the first block
 sol=linprog(np.ones(len(keys)),A_ub=np.vstack((D,A[start:start+block])),b_ub=np.r_[B,S[start:start+block]],bounds=(0,None),method='highs')
 print('nonnegative',sol.success,sol.message,flush=True)
 if sol.success: print([(k,v) for k,v in zip(keys,sol.x)if v>1e-7])
if __name__=='__main__':main(*map(int,sys.argv[1:]))
