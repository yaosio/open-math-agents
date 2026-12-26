"""Exact residual direct policy: orient 2-cube on last two positions before last zero.
Every marker edit is between two binary source tails; pick different edges.
"""
from itertools import combinations
from agent_double_pair_sparse import key,free

def policy(T):
 L=len(T);assert 0 in T and sum(T[T.index(0)+1:])<=2
 if not any(T):return None # unique1 original
 last=L-1-T[::-1].index(0);j=L-1-last
 if last<2:return None # few preceding bits; separately residual families
 a,b=T[last-2:last];i=last-1 if a==b else last-2
 if j==0 and (a,b)==(0,1) and all(T[:last-2]):
  i=last-3 # avoid the U chart edge 01--11 in all-one prefix cube
 if T[i]==1 and sum(T)==1:
  assert j==0 and (a,b)==(1,0) and last>=3
  i=0
 assert i<last
 return (2,)+T[:i]+(4,)+T[i+1:],3 if T[i]==1 else 4
if __name__=='__main__':
 for L in range(4,15):
  D={};missing=[];bad=[];nodes=0
  for m in range(L):
   for c in range(3):
    for inds in combinations(range(L-m-1),c):
     tail=[0]*(L-m-1)
     for h in inds:tail[h]=1
     T=(1,)*m+(0,)+tuple(tail)
     # exact polynomial residual generator
     r=policy(T)
     if r is None:missing.append(T);continue
     v,g=r;nodes+=1;assert free(v,6)
     p=v.index(4);assert 0 in v[1:p] or sum(x==1 for x in v[p+1:])<=2
     h=key(v,6)
     if h in D and D[h][0]!=g:bad.append((T,v,g,D[h]))
     D[h]=(g,T,v)
  print('N',L+1,'residual selected',nodes,'missing',len(missing),'bad',bad[:3],flush=True)
