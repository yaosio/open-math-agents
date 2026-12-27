import json, numpy as np
from collections import Counter
from itertools import combinations
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import sys,time
for ix in map(int,sys.argv[1:]):
 p=list(map(int,open('q5-19profile-reps.txt').read().splitlines()[ix].split()));S=p[1:20];L=[S.index(x)for x in p[20:]];H=[j for j in range(19)if j not in L]
 M=list(map(int,open(f'agent-q5-fourier19-all-{ix}.out')))
 low=np.array([sum((1-(m>>j&1))<<k for k,j in enumerate(L))for m in M]);high=np.array([[(m>>j)&1 for j in H]for m in M])
 full=np.array(M,dtype=np.int64);codim=[1 if j in L else 2 for j in range(19)];n=[2 if j in L else 3 for j in range(19)]
 # intersection lower moments and pair collision upper moments, precompute.
 C=[];b=[]
 for k in range(2,5):
  for J in combinations(range(19),k):
   dim=sum(codim[j]for j in J)
   if dim<=4:
    mask=sum(1<<j for j in J); C.append(-((full&mask)==mask).astype(int));b.append(-(2**(5-dim)-1))
 for g in range(1,32):
  P=[(i,j)for i,j in combinations(range(19),2)if S[i]^S[j]==g];slack=sum(n[i]*n[j]for i,j in P)-32
  coeff=[10 if n[i]==n[j]==3 else 3 if n[i]==n[j]==2 else 6 for i,j in P]
  C.append(sum(w*((full&((1<<i)|(1<<j)))==((1<<i)|(1<<j))).astype(int)for(i,j),w in zip(P,coeff)));b.append(12*slack+sum(w*(2**(5-codim[i]-codim[j])-1)for (i,j),w in zip(P,coeff)))
 C=np.array(C);b=np.array(b)
 mx={c:max(sum(h)for h in high[low==c])for c in set(low)}
 count=Counter();sur=[];st=time.time()
 for D in json.load(open(f'q5-19-lowimages-{ix}.json')):
  r=D['rank'];k=5-r;count[r,'start']+=1
  if sum(((1<<k)-(c==0))*mx[c]for c in D['codewords'])<84:continue
  count[r,'scalar']+=1
  # rank 4/1 first or all selected
  if r not in (1,4):continue
  Cset=D['codewords'];idx=np.flatnonzero(np.isin(low,Cset));lo=low[idx];hi=high[idx]
  E=[];f=[];FF=[X[idx]for X in C];bb=list(b)
  for c in Cset:
   v=(lo==c).astype(int);E.append(v);f.append((1<<k)-(c==0))
  for j in range(12):
   E.append(hi[:,j]);f.append(7)
   # Projected high annihilator images give exact possible per-class counts.
   opts=D['highimages'][j]
   for c in Cset:
    vals=[((8//len(U))-(c==0))if c in U else 0 for U in opts];v=(hi[:,j]*(lo==c)).astype(int)
    a,z=min(vals),max(vals)
    if a==z:E.append(v);f.append(a)
    else:FF.extend([v,-v]);bb.extend([z,-a])
  E=np.array(E);f=np.array(f);FF=np.array(FF);bb=np.array(bb)
  result=linprog(np.zeros(len(idx)),A_eq=csr_matrix(E),b_eq=f,A_ub=csr_matrix(FF),b_ub=bb,bounds=(0,None),method='highs')
  if result.success:count[r,'LPpass']+=1;sur.append(D)
  else:count[r,'LPfail']+=1
 print(ix,'conditional counts',count,'seconds',time.time()-st,flush=True)
 json.dump(sur,open(f'q5-19-lowcode-LP-rank1-4-survive-{ix}.json','w'))
