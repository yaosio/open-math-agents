"""Rank all metric box classes by the exact count of allowed relative potentials.
Then pilot smallest classes with actual graph size and capped exact SAT.
"""
import sys,itertools,numpy as np,time,json
from dbbox_general import graph
from pathlib import Path
k=int(sys.argv[1]);n=3;m=k-1
p=list(itertools.combinations(range(m),2))
D=np.array(list(itertools.product(range(n+1),repeat=m)),dtype=np.int8)
diff=np.array([D[:,i]-D[:,j]for i,j in p]).T
file='dbflow_box_classes'+(''if k==6 else str(k))+'.out'
R=[]
for s in open(file):
 c,orb=map(int,s.split());v=np.array([(c>>(2*b))&3 for b in range(len(p))],dtype=np.int8)
 count=np.sum(((diff>=-v)&(diff<=n-v)).all(axis=1))
 R.append((int(count),c,orb))
R.sort()
print('classes',len(R),'min/max',R[0][0],R[-1][0],flush=True)
print('first 30',R[:30],flush=True)
json.dump(R,open(f'dbflow-box-rank-{k}.json','w'))
