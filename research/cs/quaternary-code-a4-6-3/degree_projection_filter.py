"""Projection-degree necessary bound for d>=3, puncture d-1 columns:
neighbors of a projected vertex need different labels in all hidden
coordinates and pairwise distance >=d-2; Singleton gives <=(q-1)^2.
Count exact projected two-add/one-delete shapes passing degree bound.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys,time,json
C=Path(sys.argv[1]).read_text().split();d=int(sys.argv[2]);cols=tuple(map(int,sys.argv[3].split(',')));assert len(cols)==d-1
n=len(C[0]);m=n-len(cols);keep=[i for i in range(n)if i not in cols]
def enc(w):return sum(int(a)<<(2*i)for i,a in enumerate(w))
P=sorted(enc([w[i] for i in keep])for w in C);M=len(P);N=1<<(2*m);idx={v:i for i,v in enumerate(P)};assert len(idx)==M
def neigh(w):
 return [w^(a<<(2*i))for i in range(m)for a in (1,2,3)]
def adj(u,v):
 x=u^v;return ((x|(x>>1))&0x5555).bit_count()==1
B={w:sum(1<<idx[v]for v in neigh(w)if v in idx)for w in range(N)}
degs=[B[w].bit_count()for w in P];assert max(degs)<=9
deg9=sum(1<<i for i,v in enumerate(degs)if v==9);deg8=sum(1<<i for i,v in enumerate(degs)if v==8)
U=[w for w in range(N)if w not in idx];single=sum(B[w].bit_count()<=9 for w in U);viable=[w for w in U if B[w].bit_count()<=10];start=time.monotonic();total=0;pc=0;res=[]
for u,v in combinations(viable,2):
 a,b=B[u],B[v];e=adj(u,v);du=a.bit_count()+e;dv=b.bit_count()+e
 if du>10 or dv>10:continue
 r=(1<<M)-1
 if du==10:r&=a
 if dv==10:r&=b
 # Degree 9 with two additions becomes 11; must delete vertex itself.
 hi=deg9&a&b
 if hi:
  if hi.bit_count()>1:continue
  r&=hi
 # Degree exactly 10: either delete the vertex or one of its old neighbors.
 z=(deg9&(a^b))|(deg8&a&b)
 while z and r:
  w=z&-z;z^=w;i=w.bit_length()-1;r&=w|B[P[i]]
 if r:
  pc+=1;total+=r.bit_count()
  if len(res)<100000:
   while r:
    z=r&-r;r^=z;res.append((u,v,P[z.bit_length()-1]))
print('n,d',n,d,'cols',cols,'size',M,'projected degree histogram',dict(sorted(Counter(degs).items())),'missing',len(U),'single degree viable before old-neighbor check',single,'two-add pairs',pc,'one-delete arrangements',total,'raw arrangements',M*len(U)*(len(U)-1)//2,'seconds',time.monotonic()-start)
if total<=100000:Path(f'degree-repair-{n}-{d}-'+','.join(map(str,cols))+'.json').write_text(json.dumps(res))
