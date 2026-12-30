"""Exact complete-cycle temporal signed-statistic covariance sanity checks."""
import numpy as np,sys
from suffix_cycle import g
for m in map(int,sys.argv[1:] or [8,12,16,20]):
 Y=np.arange(1,1<<m,4,dtype=np.int64);R=Y.copy();G=np.zeros(len(Y),dtype=np.int16)
 for i in range(m):
  G+=g[(10*R)//(1<<(m-i))]
  R=(5*R)&((1<<(m-i-1))-1)
 X=G.astype(np.int64);N=len(X);s=int(X.sum())
 for t in range(7):
  J=((Y*pow(5,t,1<<m))% (1<<m)-1)//4
  cross=int((X*X[J]).sum()); cov=(cross/N-(s/N)**2)/m
  limit=6 if t==0 else -6*2**(-t)+12*5**(-t)
  print(m,t,'cross',cross,'normalized covariance',cov,'limit',limit,flush=True)
