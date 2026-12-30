"""Heuristic prioritization ONLY: learn which verified fixed slice queries
are likely to produce a checked UNSAT in a short solver budget. All
exclusions still require independent DRAT. Invariant geometric features,
held-out diagnostic, no predictive claim about untested satisfiability.
"""
import sys,json,itertools as I,numpy as np
from pathlib import Path
from sklearn.model_selection import train_test_split
from sklearn.ensemble import HistGradientBoostingClassifier
from sklearn.metrics import roc_auc_score,average_precision_score
F=np.array(list(I.product(range(3),repeat=4)),np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
T=[list(I.combinations(range(4),k)) for k in (1,2,3)]
B=[]
for k,Ts in zip((1,2,3),T):
 B.append(np.stack([F[:,t]@np.array([3**i for i in range(k-1,-1,-1)]) for t in Ts]))
def feat(P):
 P=np.array(P);n=len(P);d=D[np.ix_(P,P)];a=(D[:,P]==1).sum(axis=1);ix=np.ones(81,bool);ix[P]=False
 y=[n]+[int(np.sum(d==k)//2) for k in range(1,5)]
 for v,maxv in [(a[P],8),(a[ix],8),(np.sum(d==2,axis=1),24)]:
  y.extend(np.bincount(v,minlength=maxv+1).tolist())
  # d2 max 24, d1 max8 in 4D.
 for k,A in zip((1,2,3),B):
  h=np.concatenate([np.bincount(r[P],minlength=3**k) for r in A]);y.extend(np.bincount(h,minlength=39 if k==1 else 13 if k==2 else 5).tolist())
 # A d2 common-neighbor square in a fixed d1 induced graph.
 e=d==1;co=e.astype(np.int16)@e.astype(np.int16);y.extend([int(np.sum(co==2)),int(np.sum(co==3)),int(np.sum(co==4)),int(np.sum(co*(co-1))//8)])
 return y
cache=Path(sys.argv[4])
if cache.exists():
 X=np.load(cache)['X']
else:
 classes=[]
 for l in open(sys.argv[1]):
  i,f,n,*P=map(int,l.split());assert len(P)==n;classes.append((i,feat(P)))
 X=np.empty((len(classes),len(classes[0][1])),np.float32)
 for i,v in classes:X[i]=v
 np.savez_compressed(cache,X=X)
# First attempt only: label checked UNSAT in cap3000 vs SAT/UNKNOWN.
seen={}
for z in json.load(open(sys.argv[2])):
 if z['id'] not in seen:seen[z['id']]=int(z['verified'] and z['status']==20)
I0=np.array(list(seen));y=np.array([seen[i] for i in I0]);train,test=train_test_split(np.arange(len(I0)),test_size=.3,random_state=20261230,stratify=y)
model=HistGradientBoostingClassifier(max_iter=70,max_leaf_nodes=7,l2_regularization=3,min_samples_leaf=35,random_state=20261230)
model.fit(X[I0[train]],y[train]);pred=model.predict_proba(X[I0[test]])[:,1]
# size-only smoothed empirical baseline.
prior={n:(sum(y[j] for j in train if X[I0[j],0]==n)+2)/(sum(X[I0[j],0]==n for j in train)+10) for n in set(X[I0[train],0])}
base=np.array([prior.get(X[I0[j],0],np.mean(y[train])) for j in test])
for name,z in [('size',base),('learned',pred)]:
 k=max(1,len(test)//10);ix=np.argsort(-z)[:k];print(name,'AUC',round(roc_auc_score(y[test],z),4),'AP',round(average_precision_score(y[test],z),4),'top10% verified UNSAT',round(y[test][ix].mean(),4),'mean',round(y[test].mean(),4),flush=True)
model.fit(X[I0],y);z=model.predict_proba(X)[:,1]
# Clip heuristic weights so uncertain groups retain priority.
z=np.clip(z,.025,.8);json.dump(z.tolist(),open(sys.argv[3],'w'))
print('classes',len(X),'features',X.shape[1],'train labels',len(I0),'mean',float(y.mean()),flush=True)
