import sys,itertools,json,time,numpy as np
from dbbox_general import graph
import dbbox_sat
n=3;k=int(sys.argv[1]);m=k-1
R=json.load(open(f'dbflow-box-rank-{k}.json'));budget=int(sys.argv[2]);limit=int(sys.argv[3])
p=list(itertools.combinations(range(m),2))
st=time.perf_counter()
for count,c,orb in R[:limit]:
 T=np.zeros((m,m),np.int8)
 for b,(i,j) in enumerate(p):
  t=(c>>(2*b))&3;T[i,j]=t;T[j,i]=n-t
 V,E=graph(k,n,T)
 if len({l for a,b,l,z in E})<k**n:
  print(count,c,orb,'missing labels',len(V),len(E),'time',round(time.perf_counter()-st,3),flush=True);continue
 dbbox_sat.graph=lambda k,n,T:(V,E)
 w,r,*stats=dbbox_sat.sat(k,n,T,budget)
 print(count,c,orb,r,stats,'time',round(time.perf_counter()-st,3),flush=True)
 if w:
  json.dump(w,open(f'dbflow-rank-{k}-word.json','w'));print('FOUND',c,flush=True);break
 if time.perf_counter()-st>160:break
