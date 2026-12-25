"""Transport exact causal dual cuts by permutations preserving the goal."""
import itertools,json,sys,random
from causal_cuts import check
n,L,g=map(int,sys.argv[1:4]);d=json.load(open(sys.argv[4]));check(n,L,g,d)
ones=[i for i in range(n)if g>>i&1];zeros=[i for i in range(n)if not(g>>i&1)]
out={}
for a in itertools.permutations(ones):
 for b in itertools.permutations(zeros):
  p=dict(zip(ones,a));p.update(zip(zeros,b))
  h=['0']*(2*n);y=['0']*n
  for i in range(n):
   h[2*p[i]]=d['h'][2*i];h[2*p[i]+1]=d['h'][2*i+1];y[p[i]]=d['y'][i]
  cs=sorted((2*p[x//2]+x%2,2*p[z//2]+z%2)for x,z in d['cut'])
  v={'cut':cs,'bound':d['bound'],'h':h,'y':y,'M':d['M']};check(n,L,g,v);out[tuple(cs)]=v
print('orbit',len(out),'cut size',len(d['cut']))
with open(f'dual-orbit-{n}-{g}.json','w')as f:json.dump(list(out.values()),f)
rng=random.Random(8);C=[set(k)for k in out];A=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
for m in (n,2*n,3*n,4*n):
 tally=0
 for _ in range(1000):
  a=set(rng.sample(A,m));tally+=any(not(a&c)for c in C)
 print(m,tally,'/1000')
