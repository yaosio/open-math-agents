"""Independent direct spectral product/inverse replay, no DFS interval bounds."""
import itertools,collections,json,numpy as np,time
R=json.load(open('a49-B18-m5-column-orbits.json'))
H=np.array([[(-1)**((i&j).bit_count()%2)for j in range(16)]for i in range(16)],dtype=np.int32)
for i,a in enumerate(R):
 t=time.monotonic();B=np.array([a.count(j)+10*(j==0)for j in range(16)],dtype=np.int32);x=H@B
 ds=[[31]]+[[y for y in range(-9,12,4)if abs(y)+abs(x[j])<=13]for j in range(1,16)]
 tot=inv=valid=0
 it=itertools.product(*ds)
 for chunk in iter(lambda:list(itertools.islice(it,32768)),[]):
  Y=np.array(chunk,dtype=np.int32);tot+=len(Y)
  W=Y@H
  sel=np.all((W>=0)&(W%16==0),axis=1);N=W[sel]//16;inv+=len(N)
  if len(N):
   cap=np.array([B[np.arange(16)^j]for j in range(16)]).T
   Q=N@cap
   valid+=int(np.sum(np.all(Q>=32,axis=1)))
 print(i,'products',tot,'integral',inv,'cover',valid,'sec',round(time.monotonic()-t,4),flush=True)

