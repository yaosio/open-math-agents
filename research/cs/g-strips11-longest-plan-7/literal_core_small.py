from literal_core_topologies import topologies,build
from collections import Counter
import sys
n=int(sys.argv[1]);k=int(sys.argv[2]);maxr=int(sys.argv[3]);A=[x for x in topologies(2*n,k)if x[0]<=maxr]
fn=f'literal-core-k{k}-r{maxr}-n{n}.txt'
with open(fn,'w')as f:
 print(n,len(A),file=f)
 for T in A:
  E,G=build(2*n,T);print(len(E),len(G),file=f)
  for a,b in E:print(a,b,file=f)
  for g in G:print(*g,file=f)
print(fn,len(A),Counter(x[0]for x in A))
