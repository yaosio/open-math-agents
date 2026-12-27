import collections,itertools as it
import numpy as np
def read(f,k):
 out=collections.defaultdict(set)
 for l in open(f):
  w=l.split();out[int(w[1])].add(tuple(map(int,w[2:])))
 return out
P=read('a50-order3-f6-proj3.txt',3);R=read('a50-order3-f6-proj3-reps.txt',3)
# Explicit linear maps of F2^3 and all translations, normalize each coordinate sign.
maps=[]
for a,b,c in it.permutations(range(1,8),3):
 if c!=a^b:maps.append((0,a,b,a^b,c,a^c,b^c,a^b^c))
assert len(maps)==168
def norm(n):
 s=0
 for j in range(3):
  for y in range(6):
   w=sum(n[y*8+x]*(1-2*((x>>j)&1)) for x in range(8))
   if w:
    if w<0:s|=1<<j
    break
 return tuple(n[y*8+(x^s)] for y in range(6) for x in range(8))
def margin(n,k,j):
 m=1<<k;q=[0]*(6*m//2)
 for y in range(6):
  for x in range(m):
   z=(x&((1<<j)-1))|((x>>(j+1))<<j);q[y*m//2+z]+=n[y*m+x]
 return tuple(q)
W=np.array([[1-2*((i&j).bit_count()%2) for j in range(16)] for i in range(16)])
perm=np.array([[a^b for b in range(16)] for a in range(16)])
def feasible(n):
 n=np.asarray(n).reshape(6,16);mass=n.sum(axis=1)
 g=n@W[1:].T;s=g[1:].sum(axis=0)
 if np.any(np.abs(g[0]+3*s)>16) or np.any(np.abs(g[0]-s+4*g[1:])>16):return False
 for h in range(16):
  c=n@n[:,perm[h]].T
  z=sum((c[i,i]-(0 if h else mass[i]))//2 for i in range(6))
  if z<4-(h==0):return False
  for i in range(1,6):
   z=c[0,i]+(c[i,i]-(0 if h else mass[i]))//2+(h==0 and mass[i]>0)
   z+=sum(c[a,b] for a in range(1,6) for b in range(a+1,6) if i not in (a,b))
   if z<4:return False
 return True
for i,Ps in P.items():
 # AGL orbit coverage, independent of BFS generator ordering.
 seen=set()
 for r in R[i]:
  o=set()
  for p in maps:
   z=tuple(r[y*8+p[x]] for y in range(6) for x in range(8))
   o.add(norm(z))
  assert o<=Ps
  seen|=o
 assert seen==Ps
 idx=collections.defaultdict(list)
 for p in Ps:idx[margin(p,3,2)].append(p)
 joins=full=valid=0
 for h in R[i]:
  cand=[idx[margin(h,3,j)] for j in range(3)]
  for a in cand[0]:
   for b in cand[1]:
    if margin(a,3,0)!=margin(b,3,0):continue
    for c in cand[2]:
     if margin(a,3,1)!=margin(c,3,0) or margin(b,3,1)!=margin(c,3,1):continue
     joins+=1;opts=[]
     for y in range(6):
      cur=[]
      for root in range(h[y*8]+1):
       x=[None]*8;x[0]=root;ok=True
       # Direct adjacent-pair reconstruction and full consistency.
       for v in range(8):
        if x[v] is None or not 0<=x[v]<=h[y*8+v]:ok=False;break
        for j,p in enumerate((a,b,c)):
         u=v^(1<<j);m=(v&((1<<j)-1))|((v>>(j+1))<<j);z=p[y*8+m]-x[v]
         if not 0<=z<=h[y*8+u] or (x[u] is not None and x[u]!=z):ok=False;break
         x[u]=z
        if not ok:break
       if ok:cur.append(tuple(x)+tuple(h[y*8+v]-x[v] for v in range(8)))
      opts.append(cur)
     for chunks in it.product(*opts):
      full+=1
      if feasible(sum(chunks,())):valid+=1
 assert valid==0
 print('PASS',i,'profiles',len(Ps),'orbit reps',len(R[i]),'joins',joins,'full',full,'valid',valid,flush=True)
