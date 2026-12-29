"""Exact minimal-improvement filtering for arbitrary blocker-guided cavity."""
from adaptive_cavity_search import *
def kernel(data,D,Q):
 P,*_=data;Pset=set(P);outs=sorted(set(Q)-Pset);cs={x:sum(1<<j for j,w in enumerate(P) if sum(a!=b for a,b in zip(F[x],F[w]))<3) for x in outs}
 assert all(m and m&D==m for m in cs.values())
 n=len(outs);Z=np.array([F[x] for x in outs]);dist=np.count_nonzero(Z[:,None]!=Z[None,:],axis=2);ok=[sum(1<<int(j) for j in np.flatnonzero(dist[i]>=3)) for i in range(n)]
 blocks=[0]*99
 for i,x in enumerate(outs):
  m=cs[x]
  while m:
   b=m&-m;m-=b;blocks[b.bit_length()-1]|=1<<i
 alive=(1<<n)-1;rounds=0
 while True:
  dead=0;p=alive
  while p:
   b=p&-p;p-=b;i=b.bit_length()-1;m=cs[outs[i]]
   v=ok[i]&alive
   while m:
    z=m&-m;m-=z
    if not v&blocks[z.bit_length()-1]:dead|=b;break
  if not dead:break
  alive&=~dead;rounds+=1
 # components of blocker incidence; if any improvement exists, one component improves alone.
 comps=[]
 while alive:
  b=alive&-alive;seen=0;queue=b;old=0
  while queue:
   z=queue&-queue;queue-=z
   if z&seen:continue
   seen|=z;m=cs[outs[z.bit_length()-1]]&~old;old|=m
   while m:
    a=m&-m;m-=a;queue|=blocks[a.bit_length()-1]&alive&~seen
  alive&=~seen
  U=[outs[i] for i in range(n) if seen>>i&1];R=[P[i] for i in range(99) if old>>i&1]
  if len(U)>old.bit_count():comps.append((old,sorted(U+R),len(U)))
 return comps,rounds,n
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);rng=random.Random(20261229);rs=[]
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7];Z=prep(W)
   for k in [36,44,52,60]:
    for j in range(2):
     D,Q,out,sec=cavity(Z,k,rng);t=time.monotonic();C,rounds,n=kernel(Z,D,Q);dt=time.monotonic()-t
     print(name,k,j,'outside',n,'kernel',sum(u for d,q,u in C),'components',[(d.bit_count(),u) for d,q,u in C],'rounds',rounds,'sec',round(dt,3),flush=True)
     for c,(d,q,u) in enumerate(C):
      tag=f'kernel-{name[:-4]}-{k}-{j}-{c}';rc,ok,sec2,ncl=solve(Z,d,q,cad,trim,lim,tag);print('solve',tag,rc,ok,round(sec2,3),flush=True)
      rs.append(dict(seed=name,k=k,originalD=D,D=d,pool=q,originaloutside=n,kerneloutside=u,rounds=rounds,status=rc,verified=ok,sec=sec2));json.dump(rs,open('/tmp/a373-adaptive-kernel-manifest.json','w'),indent=2)
      if rc==10:sys.exit(0)
