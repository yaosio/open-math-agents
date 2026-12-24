"""Check disk oracle on an independent sample, including random renamings."""
import lzma,random,collections,time,resource
from disk_oracle import Oracle
from projection_bound import bits,below
rng=random.Random(29028);samples=[]
with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
 for i,line in enumerate(f):
  if i<500:samples.append(line)
  else:
   j=rng.randrange(i+1)
   if j<500:samples[j]=line
O=Oracle('corpus.sqlite');t=time.time()
for line in samples:
 n,k,v,data,*_=line.split('\t');n,k,v=map(int,(n,k,v));P=tuple(int(x,16) for x in data.split(','))
 assert O.get(P,k)==v,(P,k,v,O.get(P,k))
 perm=list(range(n));rng.shuffle(perm);Q=[0]*n
 for x in range(n):
  Q[perm[x]]=sum(1<<perm[y] for y in bits(P[x]))
 Q=tuple(Q)
 assert O.get(Q,k)==v,(P,k,v,O.get(Q,k))
 assert O.get(below(Q),n+1-k)==v
print('exact corpus identity, relabel and reversal validated',len(samples)*3,'queries; seconds',round(time.time()-t,2),'peak RSS MiB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024,1))
