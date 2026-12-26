import itertools,sys,collections
from pathlib import Path
name=Path(sys.argv[1]).stem; W=list(itertools.product(range(3),repeat=7))
C=[tuple(map(int,x.strip())) for x in Path(sys.argv[1]).read_text().splitlines()]
assert len(set(C))==99 and min(sum(a!=b for a,b in zip(x,y)) for x,y in itertools.combinations(C,2))>=3
def packed(w):return sum(x<<(2*i) for i,x in enumerate(w))
pos=[list(p) for p in itertools.combinations(range(7),5)];owners={}
for i,x in enumerate(C):
 for k,p in enumerate(pos):
  v=(k,tuple(x[j] for j in p));assert v not in owners;owners[v]=i
hist=collections.Counter()
with open(name+'.pool','w') as f:
 print(7,3,99,99,file=f);print(*map(packed,C),file=f)
 for w in W:
  if w in C:continue
  b={owners[key] for k,p in enumerate(pos) if (key:=(k,tuple(w[j] for j in p))) in owners}
  assert b=={i for i,x in enumerate(C) if sum(a!=b for a,b in zip(w,x))<3}
  hist[len(b)]+=1;print(packed(w),*sorted(b),file=f)
print(name,'blocker counts',dict(sorted(hist.items())))
cases=[ [([0,1,2,3,4,5],0),([6],2)], [([0,1,2,3],0),([4],0),([5],0),([6],0)],[([0,1,2,3],2),([4],0),([5],2),([6],2)], [([0,1],2),([2,3],2),([4,5],2),([6],1)]]
def act(w,cyc):
 a=list(w)
 for inds,typ in cyc:
  a[inds[0]]=w[inds[-1]]
  for j in range(1,len(inds)):a[inds[j]]=w[inds[j-1]]
  if typ==1:a[inds[0]]=[1,0,2][a[inds[0]]]
  if typ==2:a[inds[0]]=(a[inds[0]]+1)%3
 return tuple(a)
k=int(name.split('-')[-1]);g=[C.index(act(w,cases[k])) for w in C];assert len(set(g))==99
g0=list(range(99));powers=[g0]
while True:
 p=[g[i] for i in powers[-1]]
 if p==g0:break
 powers.append(p)
with open(name+'.sym','w') as f:
 print(len(powers),99,file=f)
 for p in powers:print(*p,file=f)
print('verified cyclic subgroup order',len(powers))
