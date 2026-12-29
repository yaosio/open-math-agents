"""A saturated four-color projection clique forces balanced XOR on both sign bits."""
from itertools import combinations
from collections import defaultdict
import json,sys
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];V=[(x,cats[k][0],cats[k][1]) for k,x,sg in slots]
K=defaultdict(set)
for T in [sum(1<<i for i in q) for q in combinations(range(4),2)]:
 W=[(x,p,s) for x,p,s in V if s&T==T];adj=[0]*len(W)
 for a,b in combinations(range(len(W)),2):
  x,p,s=W[a];y,q,u=W[b]
  if sum(a!=b for a,b in zip(p,q))+(s|u).bit_count()-T.bit_count()<3:
   adj[a]|=1<<b;adj[b]|=1<<a
 def rec(P,q):
  if len(q)==4:K[tuple(sorted(W[i][0] for i in q))].add(T);return
  while P.bit_count()>=4-len(q):
   z=P&-P;v=z.bit_length()-1;P^=z;rec(P&adj[v],q+[v])
 rec((1<<len(W))-1,[])
print('saturated 4-slot cliques',len(K),'projection masks',sum(map(len,K.values())),flush=True)
json.dump([[list(q),sorted(v)] for q,v in K.items()],open('/tmp/a373-k4-parity.json','w'))
