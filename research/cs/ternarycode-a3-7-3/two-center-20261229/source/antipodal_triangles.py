from itertools import combinations
import time
T=list(combinations(range(7),3)); E=list(combinations(range(7),2)); idx={t:i for i,t in enumerate(T)}
basis=[sum(1<<idx[f] for f in combinations((0,*t),3)) for t in T if 0 not in t]
edge_mask=[sum(1<<i for i,t in enumerate(T) if set(e)<=set(t)) for e in E]
odd=[];counts={}
x=0;t0=time.monotonic()
for j in range(1,1<<len(basis)):
 x^=basis[(j&-j).bit_length()-1]
 k=x.bit_count()
 if k%4!=2 or k>14:continue
 if any((x&m).bit_count()>2 for m in edge_mask):continue
 counts[k]=counts.get(k,0)+1;odd.append(x)
minimal=[]
for x in sorted(odd,key=int.bit_count):
 if not any(x&y==y for y in minimal):minimal.append(x)
print('odd',counts,'minimal', {k:sum(x.bit_count()==k for x in minimal) for k in counts},'seconds',time.monotonic()-t0)
with open('/tmp/a373-odd-triangle-cycles.txt','w') as f:
 for x in minimal:f.write(' '.join(str(sum(1<<i for i in t)) for j,t in enumerate(T) if x>>j&1)+'\n')
