"""Select all translated/cyclic rotated certified cores sufficiently
overlapping a 100-near-set to be reachable within radius r. Exact
image provenance and actual-word overlap saved; no absent mask implies
any exclusion, so this is optional redundant restriction only.
"""
import itertools as I,json,sys,numpy as np
from pathlib import Path
W=np.array(list(I.product(range(3),repeat=7)),np.int16);p=3**np.arange(6,-1,-1);S=set(map(int,Path(sys.argv[1]).read_text().split()));Q=np.zeros(2187,np.int16);Q[list(S)]=1
R=json.load(open(sys.argv[2]));r=int(sys.argv[3]);D={}
for i,row in enumerate(R):
 V=row['words']
 for k in range(7):
  A=W[V][:,[(j+k)%7 for j in range(7)]];T=(((W[:,None,:]+A[None,:,:])%3)@p).astype(np.int16)
  score=Q[T].sum(axis=1)
  for t in np.flatnonzero(score>=len(V)-r):
   v=tuple(sorted(map(int,T[t])));D.setdefault(v,dict(words=v,source=i,rotation=k,translation=int(t),overlap=int(score[t])))
Path(sys.argv[4]).write_text(json.dumps(list(D.values())));print('reachable global masks',len(D),'overlap min',min((x['overlap'] for x in D.values()),default=0))
