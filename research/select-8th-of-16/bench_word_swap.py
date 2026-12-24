import re,ast
from projection_bound import below,bits
s=open('ProjectionBenchcachedBlock.lean').read()
out=['import WordSwapRef','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
total=0
for i in range(24):
 q=re.search(rf'^def a{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',s,re.M)
 p=re.search(rf'^def c{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',s,re.M)
 r=re.search(rf'^def R{i} : GeneralRef := (.*)$',s,re.M)
 m,j,w,Q=q.groups();n,k,b,P=p.groups();R=r[1];n,m=int(n),int(m)
 P=ast.literal_eval(P);Q=tuple(ast.literal_eval(Q))
 arrays=[ast.literal_eval(a)for a in re.findall(r'#(\[[^\]]*\])',R)]
 perm,keep,em,z=arrays
 if ',true,some' in R:Q=below(Q)
 f=[None]*16
 for u,v in zip(em,perm):f[u]=v
 unused=[j for j in range(16)if j not in perm]
 for j in range(16):
  if f[j] is None:f[j]=unused.pop(0)
 cur=list(range(16));swaps=[]
 for j in range(16):
  if cur[j]!=f[j]:
   a,b=sorted([cur[j],f[j]]);swaps.append((a,b))
   cur=[b if x==a else a if x==b else x for x in cur]
 assert cur==f
 total+=len(swaps);S=sum(1<<j for j in em)
 pd=sum(x<<(16*j)for j,x in enumerate(P));qd=sum(x<<(16*j)for j,x in enumerate(Q))
 st='['+', '.join(f'({a},{b})'for a,b in swaps)+']'
 out.append(f'theorem t{i} : wordSwapRefCheck {n} {m} {pd} {qd} {S} #{em} #{perm} {st}=true := by decide +kernel')
out.append('#print axioms t23\nend SelectionProjection.Certificate')
open('WordSwapBench.lean','w').write('\n'.join(out)+'\n')
print('swaps',total)
