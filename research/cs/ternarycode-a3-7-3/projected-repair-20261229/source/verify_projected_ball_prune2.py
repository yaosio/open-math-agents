"""Independent literal vector replay of 100 sampled addition triples from the two-delete screen."""
from projected_ball_prune2 import *
import numpy as np,random
with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:W=[tuple(map(int,l)) for l in tar.extractfile('orbseed-3.txt').read().decode().splitlines() if len(l)==7]
P={ix[tuple(w[i] for i in range(7) if i not in (0,1))] for w in W};ps=sorted(P);pairs=list(combinations(ps,2));D=np.array(pairs)
V=np.array(F);dist=np.count_nonzero(V[:,None]!=V[None,:],axis=2);nb=(dist==1).astype(np.int8);ball=(dist<=1).astype(np.int8);old=np.zeros(243,np.int8);old[ps]=1
B0=ball@old;N0=nb@old;nbd=nb[D[:,0]]+nb[D[:,1]];bbd=ball[D[:,0]]+ball[D[:,1]];keep=np.tile(old,(len(D),1));keep[np.arange(len(D)),D[:,0]]=0;keep[np.arange(len(D)),D[:,1]]=0
j=__import__('json').load(open('/tmp/a373-orbseed-3-01-prune2.json'));t=time.monotonic()
for x,y,z,mask in j['sample']:
 b=B0+ball[x]+ball[y]+ball[z]-bbd;a=N0+nb[x]+nb[y]+nb[z]-nbd
 ok=np.all(b<=9,axis=1)&np.all((a<=4)|(keep==0),axis=1)&(a[:,x]<=4)&(a[:,y]<=4)&(a[:,z]<=4)
 v=sum(1<<int(i) for i in np.flatnonzero(ok));assert v==mask,(x,y,z)
print('independent literal replay agrees on',len(j['sample']),'nonempty triples and every deletion pair, elapsed',time.monotonic()-t)
