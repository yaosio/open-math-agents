"""Reproduce the independent 120 yes/no DFPN tests (60 exact states).
Solver audit mode disables exact corpus and upper/lower contract use."""
import struct,lzma,random,collections
rng=random.Random(162);samples=collections.defaultdict(list);counts=collections.Counter()
with lzma.open('upstream-cremer/data/groundtruth_table.tsv.xz','rt') as f:
 for l in f:
  n,k,v,ss,_,__,kind,*_=l.rstrip().split('\t');n,k,v=map(int,(n,k,v))
  if not 6<=n<=8 or k<3 or kind!='exact':continue
  P=[int(s,16) for s in ss.split(',')];counts[n]+=1
  if len(samples[n])<20:samples[n].append((n,k,v,P))
  else:
   j=rng.randrange(counts[n])
   if j<20:samples[n][j]=(n,k,v,P)
with open('small-test.bin','wb') as f:
 for group in samples.values():
  for n,k,v,P in group:f.write(struct.pack('<BBB16H',n,k,v,*P,*([0]*(16-n))))
print('small test',sum(map(len,samples.values())))
