"""Exact constructive neighborhood: preserve all but k full fibers of known 99-word triple codes.
Any size100 code has <=29 full fibers per projection, so >=4 full groups must change.
Enumerate all removals of exactly k=4,5... with blocker masks, capacity and clique search.
"""
from itertools import product,combinations
from pathlib import Path
import numpy as np,tarfile,json,time,sys
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);weights=3**np.arange(6,-1,-1);TAIL=F[:,3:]@weights[3:];PREF=F[:,:3]@(3**np.arange(2,-1,-1))
def prepare():
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7],dtype=np.int8)
   for cc in combinations(range(7),3):
    perm=list(cc)+[i for i in range(7) if i not in cc];A=W[:,perm];tail=A[:,3:]@weights[3:];v,n=np.unique(tail,return_counts=True)
    if len(v)!=33 or not np.all(n==3):continue
    # only one representative projection per seed pilot (others need separate proof if not isometric).
    M=np.count_nonzero(F[:,None,:]!=A[None,:,:],axis=2);gt={int(q):i for i,q in enumerate(v)};grp=np.array([gt[int(q)] for q in tail]);blocks=[]
    for i,row in enumerate(M):
     b=0
     for j in np.flatnonzero(row<3):b|=1<<int(grp[j])
     blocks.append(b)
    print(name,'coords',cc,'blocker count histogram',np.bincount([b.bit_count() for b in blocks]),flush=True)
    yield name,cc,A,blocks,grp;break
def calc(name,cc,A,blocks,grp,k):
 t=time.monotonic();V=[i for i,b in enumerate(blocks) if b.bit_count()<=k];target=3*k+1;idx={v:j for j,v in enumerate(V)}
 D=np.count_nonzero(F[V,None,:]!=F[None,V,:],axis=2);adj=[sum(1<<j for j in np.flatnonzero(row>=3).tolist()) for row in D]
 q={};allgroups=(1<<33)-1
 for i in V:
  b=blocks[i];r=k-b.bit_count()
  free=[j for j in range(33) if not b>>j&1]
  for a in combinations(free,r):
   mask=b|sum(1<<j for j in a);q[mask]=q.get(mask,0)|(1<<idx[i])
 print('prepared',name,k,'mask count',len(q),'candidate words',len(V),'time',time.monotonic()-t,flush=True)
 tails=[int(TAIL[i]) for i in V];tailmask=[sum(1<<j for j,t in enumerate(tails) if t==i) for i in range(81)]
 def cap(Q):
  tot=0
  for t in tailmask:
   p=Q&t
   if p:
    tot+=1;r=p
    while r:
     b=r&-r;r-=b
     if adj[b.bit_length()-1]&p:tot+=1;break
  return tot
 def color(Q):
  n=0
  while Q:
   p=Q;n+=1
   while p:
    b=p&-p;p-=b;Q-=b;p&=~adj[b.bit_length()-1]
  return n
 def search(Q,chosen,capmask):
  nonlocal nodes
  nodes+=1
  if len(chosen)==target:return chosen
  if Q.bit_count()+len(chosen)<target:return None
  if color(Q)+len(chosen)<target:return None
  while Q:
   b=Q&-Q;Q-=b;i=b.bit_length()-1;v=tails[i];n=Q&adj[i];used=capmask[v]
   if used==2:continue
   if used==1:n&=~tailmask[v]
   capmask[v]+=1;r=search(n,chosen+[i],capmask);capmask[v]-=1
   if r is not None:return r
   if Q.bit_count()+len(chosen)<target:break
  return None
 nodes=0;n0=n1=n2=0;maxpool=0
 for mask,Q in q.items():
  maxpool=max(maxpool,Q.bit_count())
  if Q.bit_count()<target:continue
  n0+=1
  if cap(Q)<target:continue
  n1+=1
  if color(Q)<target:continue
  n2+=1
  r=search(Q,[],[0]*81)
  if r is not None:
   keep=[w for w,j in zip(A,grp) if not mask>>int(j)&1];W=np.array(keep+[F[V[i]] for i in r]);assert len(W)==100 and np.all(np.count_nonzero(W[:,None]!=W[None,:],axis=2)[np.triu_indices(100,1)]>=3)
   open('/tmp/a373-ANSWER.txt','w').write('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);return
 print(name,k,'all removals',__import__('math').comb(33,k),'pool pass',n0,'tail cap pass',n1,'color pass',n2,'nodes',nodes,'maxpool',maxpool,'seconds',time.monotonic()-t,flush=True)
if __name__=='__main__':
 k=int(sys.argv[1])
 for name,cc,A,blocks,grp in prepare():
  if Path('/tmp/a373-ANSWER.txt').exists():break
  calc(name,cc,A,blocks,grp,k)
