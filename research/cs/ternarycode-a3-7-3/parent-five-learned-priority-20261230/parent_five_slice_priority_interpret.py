"""Heuristic prioritization ONLY: learn which verified fixed slice queries
are likely to produce a checked UNSAT in a short solver budget. All
exclusions still require independent DRAT. Invariant geometric features,
held-out diagnostic, no predictive claim about untested satisfiability.
"""
import sys,json,itertools as I,numpy as np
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
from sklearn.tree import DecisionTreeClassifier,export_text
from sklearn.metrics import precision_score
names=['size']+[f'pairs_d{k}' for k in range(1,5)]+[f'occupied_degree1_{k}' for k in range(9)]+[f'empty_degree1_{k}' for k in range(9)]+[f'occupied_degree2_{k}' for k in range(25)]+[f'single_marginal_occupancy{k}' for k in range(39)]+[f'pair_marginal_occupancy{k}' for k in range(13)]+[f'triple_marginal_occupancy{k}' for k in range(5)]+['common_neighbors2','common_neighbors3','common_neighbors4','squares']
J={}
for z in json.load(open(sys.argv[1])):
 if z['id'] not in J:J[z['id']]=z
X=np.array([feat(z['P']) for z in J.values()]);y=np.array([int(z['verified'] and z['status']==20) for z in J.values()]);assert X.shape[1]==len(names)
train,test=train_test_split(np.arange(len(y)),test_size=.3,random_state=20261230,stratify=y)
for k in (3,5):
 model=DecisionTreeClassifier(max_depth=k,min_samples_leaf=35,random_state=20261230);model.fit(X[train],y[train]);pred=model.predict_proba(X[test])[:,1]
 print('depth',k,'AUC',roc_auc_score(y[test],pred),'AP',average_precision_score(y[test],pred));print(export_text(model,feature_names=names,show_weights=True))
