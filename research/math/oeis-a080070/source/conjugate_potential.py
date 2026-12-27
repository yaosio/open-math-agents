import numpy as np
from scipy.optimize import linprog
from conjugate_orbit import *
from functools import lru_cache
import sys, collections
@lru_cache(None)
def feats(x):
 if not x:return collections.Counter()
 a,b=nodes[x]
 out=feats(a)+feats(b)
 out['nodes']+=1
 out['leaf']+=int(b==0)
 out['sole root']+=int(a==0)
 out['first? child']+=int(a==0 and b!=0)
 out['end? child']+=int(a!=0 and b==0)
 out['fork']+=int(a!=0 and b!=0)
 out['rootcount<=k',min(8,rootcount(x))]+=1
 out['childcount',min(8,rootcount(b))]+=1
 out['shape',min(7,size(a)),min(7,size(b))]+=1
 return out
def feature(x):
 c=collections.Counter()
 for k in range(6):
  for key,v in feats(x).items():c[k,key]+=v
  c[k,'roots']=rootcount(x)
  c[k,'depthsum']=depthsum(x)
  c[k,'tip',min(8,rootcount(x))]+=1
  x=F(x)
 return c
def main(N,start):
 rows=[feature(0)];marks=[False]
 for n,x,m in globals()['marks'](N):rows.append(feature(x));marks.append(m)
 keys=sorted(set().union(*(r.keys()for r in rows)),key=str);a=np.array([[r[k]for k in keys]for r in rows],float)
 slack=start-3*sum(marks[:start+1]);d=np.diff(a[start:],axis=0);b=1-3*np.array(marks[start+1:],float)
 print('N',N,'start',start,'slack',slack,'features',len(keys),flush=True)
 sol=linprog(np.ones(len(keys)),A_ub=np.vstack((d,a[start:start+1])),b_ub=np.r_[b,slack],bounds=(0,None),method='highs')
 print(sol.success,sol.message,flush=True)
 if sol.success:print([(k,v)for k,v in zip(keys,sol.x)if abs(v)>1e-7])
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]))
