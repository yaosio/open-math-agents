"""Deduplicate the fixed-core portfolio by exact reachability and graph inclusion."""
exec(open('core_reach_saturation.py').read().split('for f in sys.argv[1:]:')[0])
from itertools import combinations
from collections import defaultdict
k=int(sys.argv[1]);A0=[tuple(sorted(tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()))for f in sys.argv[2:]]
cores=set(c for A in A0 for i in range(k+1)for c in combinations(A,len(A)-i))
def sub(a,b):return all(x&y==x for x,y in zip(a,b))
classes=defaultdict(list);cover=0
for A in sorted(cores,key=lambda a:(len(a),a)):
 G=graph(A);R=reach(G);V=classes[R]
 if any(sub(g,G)for g,a in V):cover+=1;continue
 V[:]=[(g,a)for g,a in V if not sub(G,g)]
 V.append((G,A))
minimal=[a for v in classes.values()for g,a in v]
print('raw cores',len(cores),'reachability classes',len(classes),'inclusion-minimal representatives',len(minimal),'dominated',len(cores)-len(minimal),flush=True)
Path('core-reach-antichain-k'+str(k)+'.txt').write_text('\n'.join(' '.join(f'{p},{e}'for p,e in a)for a in sorted(minimal,key=lambda a:(-len(a),a)))+'\n')
