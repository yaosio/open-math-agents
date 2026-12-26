"""Explore width-three boxes with extreme comparisons 0/3, not just 1/2.
The directed triangle conditions come from the pure runs.
"""
import itertools,numpy as np,time,json
from dbbox_general import graph
n=3;k=6;m=k-1
pairs=list(itertools.combinations(range(m),2))
def valid(T):
 return all(T[i,j]+T[j,l]>=T[i,l] for i,j,l in itertools.permutations(range(m),3))
def check(T,name):
 assert valid(T)
 V,E=graph(k,n,T);L=len({l for a,b,l,c in E})
 print(name,len(V),len(E),L,flush=True)
 if L==k**n:
  with open(f'dbflow-{n}-{k}-{name}.in','w')as f:
   print(len(V),len(E),k**n,file=f)
   for a,b,l,c in E:print(a,b,l,c,file=f)
  return len(E),name
 return 10**9,name
result=[]
for partition in itertools.product(range(m),repeat=m):
 # ordered contiguous levels, normalize by listing counts (compositions)
 if list(partition)!=sorted(partition) or set(partition)!=set(range(max(partition)+1)):continue
 for within in (1,2):
  T=np.zeros((m,m),np.int8)
  for i,j in pairs:
   t=0 if partition[i]<partition[j] else within
   T[i,j]=t;T[j,i]=3-t
  if valid(T):result.append(check(T,'levels'+''.join(map(str,partition))+str(within)))
print('best',sorted(result)[:10],flush=True)
