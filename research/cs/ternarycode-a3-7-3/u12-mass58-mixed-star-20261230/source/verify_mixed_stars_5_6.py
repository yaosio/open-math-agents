from itertools import product,combinations
from functools import lru_cache
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
def bits(s):
 while s:
  b=s&-s;s^=b;yield b.bit_length()-1
def enum(P,k,S=0):
 if not k:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from enum(P&A[i],k-1,S|b)
def max5(P,lim):
 X=list(enum(P,5));adj=[sum(1<<j for j,y in enumerate(X) if i!=j and not x&y) for i,x in enumerate(X)]
 def has(m,k):
  if not k:return True
  while m.bit_count()>=k:
   b=m&-m;m^=b;i=b.bit_length()-1
   if has(m&adj[i],k-1):return True
  return False
 return next(k for k in range(min(lim,P.bit_count()//5),-1,-1) if has((1<<len(X))-1,k))
for n in (4,5,6):
 mx=[-1]*7
 for l in open(f'../scratch-cache/size{n}-orbit-reps.log'):
  if not l.startswith('rep '):continue
  S=sum(1<<int(x) for x in l.split()[1:1+n]);P=(1<<81)-1
  for i in bits(S):P&=B[i]
  X=list(enum(P,6));U=[set() for _ in range(7)];U[0].add(0)
  def dfs(k,start,used):
   U[k].add(used)
   for j in range(start,len(X)):
    if not used&X[j]:dfs(k+1,j+1,used|X[j])
  dfs(0,0,0)
  b=[-1]*7
  for k,uu in enumerate(U):
   for z in uu:
    if b[k]==6-k:break
    b[k]=max(b[k],max5(P&~z,6-k))
   mx[k]=max(mx[k],b[k])
  print('rep',n,list(bits(S)),b,flush=True)
 print('max5 additional by exact6 count',n,mx,flush=True)
