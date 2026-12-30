"""Independent replay of conditional slice-cap learned nogoods."""
from pathlib import Path
import sys,json,itertools,time
from cnf_counter import CNF
p=Path('../scratch-cache')
for k in map(int,sys.argv[1:]):
 z=list(map(int,(p/f'order12-hardpool{k}.txt').read_text().split()));W=z[1:];assert z[0]==len(W)==len(set(W))
 core=list(map(int,(p/f'order12-hardcore{k}.txt').read_text().split()));need=100-len(core)
 D=lambda x:tuple(x//3**i%3 for i in range(7));U=list(map(D,W));R=list(map(D,core))
 hd=lambda x,y:sum(a!=b for a,b in zip(x,y))
 assert {x for x in range(2187) if all(hd(D(x),v)>=3 for v in R)}==set(W)
 A=[sum(1<<j for j,y in enumerate(U) if hd(x,y)>=3) for x in U]
 allm=(1<<len(W))-1;memo={};nodes=0
 def exists(P,n):
  global nodes
  nodes+=1
  if n<=0:return True
  if P.bit_count()<n:return False
  if memo.get(P,10**9)<=n:return False
  orig=P;vs=[];bs=[];c=0;Q=P
  while Q:
   c+=1;Z=Q
   while Z:
    i=Z.bit_length()-1;b=1<<i;vs.append(i);bs.append(c);Q^=b;Z&=~(b|A[i])
  for i,b in zip(vs[::-1],bs[::-1]):
   if b<n:break
   if exists(P&A[i],n-1):return True
   P^=1<<i
  memo[orig]=min(n,memo.get(orig,n));return False
 data=json.loads((p/f'order12-hardpool{k}-slice-learn.json').read_text());assert data['need']==need
 base=p/f'order12-hardpool{k}-correct.cnf'
 if not base.exists():raise FileNotFoundError(base)
 with base.open() as f:_,_,nv,nc=f.readline().split()
 C=CNF(int(nv));groups={}
 for r in data['bounds']:
  vs=r['variables'];mask=sum(1<<(i-1) for i in vs);assert not exists(mask,r['cap']+1)
  if r['cap']<len(vs):C.atmost(vs,r['cap'])
 for r in data['records']:
  key=tuple(r['pos'])
  if key not in groups:
   g={}
   for j,w in enumerate(U):
    v=tuple(w[i] for i in key);g[v]=g.get(v,0)|(1<<j)
   groups[key]=list(g.values())
  anchor=[v-1 for v in r['anchor']];assert all(A[i]>>j&1 for i,j in itertools.combinations(anchor,2))
  Q=allm
  for i in anchor:Q&=A[i]
  assert len(r['caps'])==len(groups[key])
  for m,b in zip(groups[key],r['caps']):assert not exists(Q&m,b+1)
  assert len(anchor)+sum(r['caps'])==r['upper']<need
  C.add(*[-i-1 for i in anchor])
 out=p/f'order12-hardpool{k}-slice-strengthened.cnf'
 with base.open() as f,out.open('w') as g:
  f.readline();g.write(f'p cnf {C.n} {int(nc)+len(C.C)}\n')
  import shutil
  shutil.copyfileobj(f,g);g.writelines(' '.join(map(str,r))+' 0\n' for r in C.C)
 print('VERIFIED',k,len(data['records']),'nogoods',len(data['bounds']),'slice caps',nodes,'nodes',flush=True)
