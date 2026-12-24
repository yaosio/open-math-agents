"""Only Astra's unrestricted bipartite edge-cost theorem, no other forcing
heuristics. Lower rank values are published/external for this screen."""
import sys
from projection_bound import below,induced,TABLE,bits
def cost(P):
 B=below(P)
 if any(P[i] and B[i] for i in range(len(P))):return None
 return sum(x.bit_count()for x in P)
rows=0;fullHits=0;rowParents=0
for line in open(sys.argv[1]):
 sid,i,n,k,b,g,*P=map(int,line.split());P=tuple(P);B=below(P);rows+=1
 t=cost(P)
 if t is not None and TABLE[n][min(k,n+1-k)-1]-t>b:
    fullHits+=1;print('full',sid,i,n,k,b,g);continue
 good=0;out=[]
 for v in range(n):
    Q=induced(P,((1<<n)-1)^(1<<v));t=cost(Q)
    if t is None:continue
    if (not P[v] and k<n and TABLE[n-1][min(k,n-k)-1]-t>=b)or(not B[v] and k>1 and TABLE[n-1][min(k-1,n-k+1)-1]-t>=b):
       good|=1<<v;out.append(f'{v}:{t}')
 if good:rowParents+=1;print('row',sid,i,n,k,b,g,good,*out)
print('parents',rows,'full',fullHits,'rowParents',rowParents)
