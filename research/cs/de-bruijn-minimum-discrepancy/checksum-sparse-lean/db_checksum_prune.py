"""Remove every unnecessary branch of a connected terminal witness.
Keep all forced orbits, all core cycles, and all neighbors of kept
non-star orbits, plus their ancestral paths. This yields a smaller
exact certificate for the same generic terminal-assembly theorem."""
import json,sys,itertools,time
from db_A_pair_gadget import encode
def prune(path):
 st=time.perf_counter();d=json.load(open(path));n=d['n'];m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 core=d['core'];cycles=core['cycles'];O=d['ordinary'];N=len(cycles)
 oid={int(s):i for i,cy in enumerate(cycles)for s in cy};corestates=set(oid)
 for o,(s,z) in enumerate(O,N):
  a=s
  while a not in oid:oid[a]=o;a=F(a)
  assert a==s
 root=oid[0];parent={};edge={}
 for s,t in d['swaps']:
  x,y=oid[s],oid[t]
  assert x==root or x in parent
  assert y!=root and y not in parent
  parent[y]=x;edge[y]=(s,t)
 assert len(parent)+1==N+len(O)
 keep={root};queue=[]
 def mark(x):
  while x not in keep:
   keep.add(x);queue.append(x);x=parent[x]
 # Every core cycle and every forced representative is necessary.
 for o in range(N):mark(o)
 for w in itertools.product(range(3),repeat=n):mark(oid[encode(w)])
 # Core may be variable on all its states. Include every same-tail
 # neighbor; this covers all one-coordinate edits by register phases.
 for s in corestates:
  for b in range(5):mark(oid[b*m+s%m])
 # Closure under neighbors of every kept non-single-transfer orbit;
 # newly included ancestral paths may contain more such orbits.
 ps=[5**j for j in range(n)]
 for o in queue:
  if o<N:continue
  s,z=O[o-N]
  if sum(abs(v-1)for v in z)<=2:continue
  for p in ps:
   a=s//p%5
   for b in range(5):mark(oid[s+(b-a)*p])
 ordinary=[row for o,row in enumerate(O,N)if o in keep]
 swaps=[[s,t]for s,t in d['swaps']if oid[t]in keep]
 assert len(swaps)==N+len(ordinary)-1
 # All kept paths still have all ancestors, no unexplained side edges.
 for s,t in swaps:assert oid[s]in keep
 out={'n':n,'core':core,'ordinary':ordinary,'swaps':swaps}
 target=f'dbterminal-checksum-pruned-{n}-5.json';json.dump(out,open(target,'w'))
 states=sum(1 for o in oid.values()if o in keep)
 print(n,'orbits',N+len(O),'->',N+len(ordinary),'states',len(oid),'->',states,'sec',round(time.perf_counter()-st,3),flush=True)
if __name__=='__main__':
 for p in sys.argv[1:]:prune(p)
