"""Validate the two independently computed profile counts and all upper rectangles."""
import itertools,json,re,numpy as np
from pathlib import Path
A=np.array([(a,b,63^a^b) for a in range(64) for b in range(64) if not a&b]).T
ind={}
for line in open('tt3/results/profile16-independent.log'):
 if line.startswith('pattern '):
  p,k,pairs,pruned,checked,fail,passed=map(int,re.findall(r'\d+',line))
  assert checked+pruned==pairs
  ind[p,k]=(fail,passed)
total={19:[0,0],20:[0,0]}
for p in range(8):
 h=np.loadtxt(f'tt3/results/local8bitset-{p}.txt',dtype=np.int64)
 assert h[:,0].sum()==152320
 v=h[:,1:];assert v.shape[1]==64 and set(v[:,0])=={4,5,6}
 n={b:int((v[:,0]==b).sum()) for b in (4,5,6)}
 basecount=sum(n[a]*n[b]*n[c] for a,b,c in itertools.combinations_with_replacement(n,3))
 for k in (19,20):
  d=json.load(open(f'tt3/results/profile16-{p}-{k}.json'))
  assert d['status']=='complete'
  assert (d['fail'],d['pass'])==ind[p,k]
  assert d['fail']+d['pass']==basecount
  # Every rectangle is a valid componentwise upper-bound failure region.
  r=np.asarray(d['reps'],dtype=np.int8)
  for start in range(0,len(r),1024):
   z=r[start:start+1024]
   assert (sum(z[:,i,A[i]] for i in range(3)).max(axis=1)<k).all()
  if k==19:assert (r[:,:2,0]<=5).all()
  if k==20 and p in (2,5):assert (r[:,:,0].min(axis=1)<6).all()
  total[k][0]+=d['fail'];total[k][1]+=d['pass']
  print(p,k,n,d['fail'],d['pass'],len(r))
for k,(f,p) in total.items():
 print('TOTAL',k,'FAIL',f,'PASS',p,'ALL',f+p,'PERCENT PASS',100*p/(f+p))
