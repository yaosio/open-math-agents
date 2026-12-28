import numpy as np,sys,time,itertools,json
pat=int(sys.argv[1]);tar=int(sys.argv[2]);budget=float(sys.argv[3]) if len(sys.argv)>3 else 120
p=np.loadtxt(f'tt3/results/local8bitset-{pat}.txt',dtype=np.int64)[:,1:].astype(np.int16)
alloc=np.array([(a,b,63^a^b) for a in range(64) for b in range(64) if not(a&b)]).T
class Node:
 __slots__=('ids','lo','hi','children')
 def __init__(self,ids):
  self.ids=ids;self.lo=p[ids].min(axis=0);self.hi=p[ids].max(axis=0);self.children={}
 def split(self,m):
  if m not in self.children:
   vals=p[self.ids,m];self.children[m]=[Node(self.ids[vals==v]) for v in np.unique(vals)]
  return self.children[m]
start=time.monotonic();count=solved=0;reps=[];num=0;skip=0
def rec(a,b,c):
 global count,solved,num,skip
 count+=1
 if count%10000==0:
  print(count,len(reps),num,skip,round(time.monotonic()-start,2),flush=True)
  if time.monotonic()-start>budget:raise TimeoutError
 ns=(a,b,c)
 h=sum(n.hi[alloc[i]] for i,n in enumerate(ns));ifail=h.max()
 sz=np.prod([len(n.ids) for n in ns],dtype=np.int64)
 if ifail<tar:
  num+=sz;reps.append([n.hi.tolist() for n in ns]);return
 l=sum(n.lo[alloc[i]] for i,n in enumerate(ns))
 if l.max()>=tar:skip+=sz;return
 # choose best allocation: maximize lower; then fewest uncertain groups/gap, choose most balanced split
 candidates=np.flatnonzero(h>=tar);best=candidates[np.argmax(l[candidates]*10-h[candidates])]
 order=sorted(range(3),key=lambda i:(ns[i].hi[alloc[i,best]]-ns[i].lo[alloc[i,best]],len(ns[i].ids)),reverse=True)
 g=order[0];m=alloc[g,best];assert ns[g].hi[m]>ns[g].lo[m]
 for child in ns[g].split(m):
  v=list(ns);v[g]=child;rec(*v)
try:
 ns=[Node(np.flatnonzero(p[:,0]==i)) for i in (4,5,6)]
 for a,b,c in itertools.combinations_with_replacement(ns,3):rec(a,b,c)
 status='complete'
except TimeoutError:status='timeout'
print('FINAL',status,pat,tar,count,len(reps),num,skip,time.monotonic()-start,flush=True)
json.dump({'pat':pat,'target':tar,'status':status,'reps':reps,'nodes':count,'fail':int(num),'pass':int(skip)},open(f'tt3/results/profile16-{pat}-{tar}.json','w'),separators=(',',':'))
