from astra_rank8_radical import *
from itertools import product
from collections import Counter
surv=json.load(open('astra-rank8-D77-final-survivors.json')); out=[];live=[]
for t,n,ms in surv:
 D,R,m,k,ys=t; n1,n3,n5=next(s[2:5]for s in odd(-1,8,D,True)if s[:2]==(R,m) and s[5]==k)
 for mask in ms:
  # At each nonzero frequency on U, invert 4 signed Walsh values on K.
  # Principal U character contributes four values [25,ys...] to Y hist.
  Ycnt={a:b-int(a==25)-ys.count(a) for a,b in zip((1,-3,5,-7),(n1,n3,n5,k))}
  assert sum(Ycnt.values())==1020
  cols=[]
  for Y in product((1,-3,5,-7),repeat=4):
   X=[sum(sgn(i,j)*y for j,y in enumerate(Y)) for i in range(4)]
   if any(w%2 for w in X):continue
   X=[w//2 for w in X]
   if any(abs(w)>ni or w%4!=ni%4 or (mask>>i&1 and abs(w)==ni) or (ni==10 and abs(w)not in(2,6))for i,(w,ni)in enumerate(zip(X,n))):continue
   cols.append([1]+[Y.count(a)for a in(1,-3,5,-7)]+[w*w for w in X]+[int(abs(w)==6)for w,ni in zip(X,n)if ni==10])
  target=[255]+list(Ycnt.values())+[256*ni-ni*ni for ni in n]+[45 for ni in n if ni==10]
  cert=cert_group(np.array(cols).T,target,1) if cols else (None,-1)
  print(t,n,mask,len(cols),bool(cert),flush=True)
  (out if cert else live).append([t,n,mask,cert[0] if cert else None])
json.dump({'excluded':out,'live':live},open('astra-rank8-D77-block-spectra.json','w'))
