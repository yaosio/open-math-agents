import numpy as np,itertools
M=np.array([(a,b,63^a^b) for a in range(64) for b in range(64) if not(a&b)])
for pat in range(8):
 p=np.loadtxt(f'tt3/results/minlocal8base-{pat}.txt',dtype=np.int64)[:,1:]
 by={i:p[p[:,0]==i] for i in (4,5,6)}
 print('pat',pat,'baselines',{i:len(ps) for i,ps in by.items()})
 for ia,ib,ic in itertools.combinations_with_replacement((4,5,6),3):
  a,b,c=by[ia],by[ib],by[ic]
  mn=30;fails=[0,0];sample=None
  for pa in a:
   for pb in b:
    x=(pa[M[:,0]]+pb[M[:,1]])[None,:]+c[:,M[:,2]]
    mx=x.max(axis=1)
    mn=min(mn,int(mx.min()))
    fails[0]+=int((mx<19).sum());fails[1]+=int((mx<20).sum())
  print((ia,ib,ic),mn,fails)
