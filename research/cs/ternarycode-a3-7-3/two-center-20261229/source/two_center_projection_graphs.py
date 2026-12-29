"""Any selected projected-conflict graph on k signs must be 2^k-colorable."""
from itertools import combinations
from collections import Counter
import json,sys
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots']
allcliques=set();join=set();summary=[]
for T in [sum(1<<i for i in q) for q in combinations(range(4),2)]:
 V=[(k,x) for k,x,sg in slots if cats[k][1]&T==T];X=[x for k,x in V]
 adj=[0]*len(V)
 for a,b in combinations(range(len(V)),2):
  j,x=V[a];k,y=V[b];p,u,*_=cats[j];q,v,*_=cats[k]
  fixed=sum(i!=l for i,l in zip(p,q))+(u^v).bit_count()
  # If signs on T agree, even maximal differences outside T cannot reach 3.
  if fixed+((u&v)&~T).bit_count()<3:
   adj[a]|=1<<b;adj[b]|=1<<a
 edges=sum(x.bit_count() for x in adj)//2
 ncl=0
 def visit(P,path):
  global ncl
  if len(path)==5:
   ncl+=1;allcliques.add(tuple(sorted(X[i] for i in path)));return
  while P.bit_count()>=5-len(path):
   z=P&-P;P^=z;v=z.bit_length()-1;visit(P&adj[v],path+[v])
 visit((1<<len(V))-1,[])
 # For adjacent pair, chordless C5 among common neighbors impossible (requires another 3 colors).
 def bits(P):
  while P:
   b=P&-P;P^=b;yield b.bit_length()-1
 nl=0
 for a,b in combinations(range(len(V)),2):
  if not(adj[a]>>b&1):continue
  common=adj[a]&adj[b]
  if common.bit_count()<5:continue
  for u in bits(common):
   for v in bits(common&adj[u]&~((1<<(u+1))-1)):
    for w in bits(common&adj[v]&~adj[u]&~((1<<(u+1))-1)):
     for y in bits(common&adj[w]&~adj[u]&~adj[v]&~((1<<(u+1))-1)):
      for z in bits(common&adj[y]&adj[u]&~adj[v]&~adj[w]&~((1<<(v+1))-1)):
       # Distinctness; chordless cycle u-v-w-y-z-u.
       if len({u,v,w,y,z})!=5:continue
       nl+=1;join.add(tuple(sorted(X[i] for i in [a,b,u,v,w,y,z])))
 summary.append((T,len(V),edges,ncl,nl));print(summary[-1],flush=True)
print('unique K5',len(allcliques),'K2 join C5',len(join),flush=True)
with open('/tmp/a373-projection-graph-cuts.json','w') as f:json.dump(dict(K5=sorted(allcliques),K2C5=sorted(join),summary=summary),f)
