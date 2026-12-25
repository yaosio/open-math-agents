"""Build canonical rooted functional shapes, ordered by cyclability and
few leaves. No 2cycle source SCC in strong >=51 candidate, by proof.
"""
from functional_literal_topologies import graphs
from collections import Counter
from pathlib import Path
import sys
def build(G):
 E=[];cycles=[];at=0
 def tree(t,v):
  nonlocal at
  for ch in t:
   w=at;at+=1;E.append((v,w));tree(ch,w)
 for c in G:
  roots=list(range(at,at+len(c)));at+=len(c);cycles.append(roots)
  for i,v in enumerate(roots):E.append((v,roots[(i+1)%len(c)]))
  for v,t in zip(roots,c):tree(t,v)
 n=at;out=Counter(a for a,b in E);par={b:a for a,b in E}
 leaf=[par[i]if not out[i]else -1 for i in range(n)]
 return E,cycles,leaf
if __name__=='__main__':
 n=int(sys.argv[1])if len(sys.argv)>1 else 14
 A=[build(x)for x in graphs(n,3)]
 A.sort(key=lambda x:(sum(p>=0 for p in x[2]),-sum(map(len,x[1])),len(x[1]),x))
 with open(f'functional-strong-n{n}.txt','w')as f:
  print(n,len(A),file=f)
  for E,C,leaf in A:
   print(len(E),len(C),file=f)
   for a,b in E:print(a,b,file=f)
   for c in C:print(len(c),*c,file=f)
   print(*leaf,file=f)
 print('n',n,'topologies',len(A),'leaf distribution',Counter(sum(p>=0 for p in x[2])for x in A))
