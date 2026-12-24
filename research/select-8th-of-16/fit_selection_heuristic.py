"""Fit search PRIORITY only; never a proof bound. Hold out whole largest
size n=12 rather than random nearby posets. Test linear models for
cheap extrapolatable features; compare Cremer's published predictor."""
import numpy as np,json
D=np.genfromtxt('selection-features.csv',delimiter=',',skip_header=1)
n,k,c,phi,lo,e,mn,mx,md,d2,v=D.T
F=np.column_stack([np.ones(len(D)),n,k,c,phi,lo,e/n,mn,mx,md,d2/n])
names=['intercept','n','k','logc','logphi','static','edges/n','mins','maxs','maxdeg','degree2/n']
train=n<=11;test=n==12
base=-1.076454-.081455*n+1.780707*c
def score(name,pred):
 err=(pred-v)[test]
 print(name,'holdout n12',len(err),'MAE',round(float(np.mean(abs(err))),4),'RMSE',round(float(np.sqrt(np.mean(err**2))),4),'bias',round(float(np.mean(err)),4),'rounded exact',round(float(np.mean(np.rint(pred[test])==v[test])),4),flush=True)
score('published',np.maximum(lo,base))
models={}
for inds in ([0,1,2,3,4,5],[0,1,2,3,4,5,6,7,8,9,10]):
 X=F[:,inds];coef=np.linalg.lstsq(X[train],v[train],rcond=None)[0];pred=np.maximum(lo,X@coef)
 score('fit '+str([names[i] for i in inds]),pred);models[str(len(inds))]=[names[i] for i in inds],coef.tolist()
 print('coefficients',models[str(len(inds))],flush=True)
json.dump(models,open('selection-heuristic-model.json','w'),indent=2)
