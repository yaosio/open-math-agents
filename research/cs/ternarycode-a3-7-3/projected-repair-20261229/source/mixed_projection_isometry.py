"""Exact rooted Hamming-isometry canonicalization of projected mixed-code sets."""
import itertools,numpy as np,collections,time,json
F=np.array(list(itertools.product(range(3),repeat=5)),dtype=np.int16);weights=3**np.arange(4,-1,-1);maps=[]
for p in itertools.permutations(range(5)):
 for s in itertools.product((1,2),repeat=5):maps.append(((F[:,p]*s)%3)@weights)
M=np.array(maps,dtype=np.int16)
def canon(P):
 P=np.array(P,dtype=np.int16);D=np.count_nonzero(P[:,None]!=P[None,:],axis=2)
 v=[tuple(np.bincount(row,minlength=6)) for row in D];f=collections.Counter(v);z=min(f,key=lambda a:(f[a],a));best=None
 for i,x in enumerate(P):
  if v[i]!=z:continue
  ids=((P-x)%3)@weights;out=np.sort(M[:,ids],axis=1).astype('>u1')
  # values 0..242 fit one byte; byte order lexicographic equals row order
  q=min(row.tobytes() for row in out)
  if best is None or q<best:best=q
 return best,z,f[z]
if __name__=='__main__':
 t=time.monotonic();G=collections.defaultdict(list)
 for i,l in enumerate(open('/tmp/a373-cameron-examples100.txt')):
  P=sorted({tuple(map(int,w[3:])) for w in l.split()});q,z,n=canon(P);G[q].append(i);print(i,z,n,flush=True)
 print('exact classes',list(G.values()),'seconds',time.monotonic()-t,flush=True);json.dump(list(G.values()),open('/tmp/a373-mixed-proj-isometry.json','w'))
