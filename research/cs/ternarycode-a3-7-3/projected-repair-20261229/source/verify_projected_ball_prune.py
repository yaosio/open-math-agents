from projected_ball_prune import *
import numpy as np
with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
 W=[tuple(map(int,l)) for l in tar.extractfile('orbseed-3.txt').read().decode().splitlines() if len(l)==7]
coords=(0,1);P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};ps=sorted(P)
# Independent direct distance array broadcasts for every deletion and added pair
V=np.array(F);dist=np.count_nonzero(V[:,None]!=V[None,:],axis=2);nb=dist==1;ball=dist<=1;old=np.zeros(243,np.int8);old[ps]=1
B0=ball@old;N0=nb@old;nbd=nb[ps,:];bbd=ball[ps,:];keep=np.tile(old,(99,1));keep[np.arange(99),ps]=0
n=0;t=time.monotonic();expected,allowed,h=prune(P)
for x,y in combinations(sorted(set(range(243))-P),2):
 b=B0+ball[x]+ball[y]-bbd;a=N0+nb[x]+nb[y]-nbd
 mask=np.all(b<=9,axis=1)&np.all((a<=4)|(keep==0),axis=1)&(a[:,x]<=4)&(a[:,y]<=4)
 actual=[ps[i] for i in np.flatnonzero(mask)]
 assert actual==allowed.get((x,y),ps),(x,y,actual,allowed.get((x,y),ps))
 n+=len(actual)
assert n==expected
print('independent full vectorized replay',n,'seconds',time.monotonic()-t)
