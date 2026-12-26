"""Finite exact local K7 N4/5: choose free exits from anywhere on connected
two-pair core, not just designated uniform R. Check all compatible stars
and small free-orbit paths, maintaining a simultaneous palette."""
from itertools import product
from collections import deque
from functools import lru_cache
import json
K=7;U=(1,)*K
def F(w):return w[1:]+((w[0]+1)%K,)
@lru_cache(None)
def orbit(w):
 Q=[w];v=F(w)
 while v!=w:Q.append(v);v=F(v)
 return tuple(Q)
def key(w):return min(orbit(w))
def free(w):return all(h in w or ((h-1)%K in w and(h+1)%K in w and w.index((h-1)%K)<len(w)-1-w[::-1].index((h+1)%K))for h in range(K))
def star(a,d):return tuple(1+int(h==a)-int(h==d)for h in range(K))
def shift(z,q):return tuple(z[(h-q)%K]for h in range(K))
def color(z):
 if z==U:return (0,0)
 if sorted(z)==[0]+[1]*(K-2)+[2]:return (z.index(2),z.index(0))
 return None
def norm(a,d):return (0,0)if a==d else (a,d)
def options(c,delta):
 a,d=c
 if a==d:return [norm(h,(h+delta)%K)for h in range(K)]
 return sorted(set((norm(a,(d+delta)%K),norm((a-delta)%K,d))))
def core(T):
 N=len(T)+2;i=T.index(1);T1=T[:i]+(0,)+T[i+1:];Z={}
 def pair(x,y,zx,zy):
  for w,z in((x,zx),(y,zy)):
   O=orbit(w);assert len(O)==K*N
   for i,v in enumerate(O):Z[v]=shift(z,((i-1)%(K*N))//N)
 pair((2,0)+T,(4,0)+T,star(5,4),star(4,5))
 pair((6,)+T+(4,),(1,)+T+(4,),star(2,1),star(1,2))
 for w in((3,0)+T,(3,1)+T1):
  for v in orbit(w):Z[v]=U
 return Z
def starts(T):
 A={}
 for w,z in core(T).items():
  for h in range(K):
   if h==w[0]:continue
   v=(h,)+w[1:]
   if not free(v):continue
   zz=list(z);zz[(w[0]+1)%K]+=1;zz[(h+1)%K]-=1;c=color(tuple(zz))
   if c is None:continue
   A.setdefault((key(v),c),(w,v))
 return [(w,c,e)for(w,c),e in A.items()]
@lru_cache(None)
def edges(w):
 R=[]
 for i,x in enumerate(w):
  for y in range(K):
   if y==x:continue
   v=w[:i]+(y,)+w[i+1:]
   if free(v):R.append((key(v),(y-x)%K,(i,y,v)))
 return tuple(R)
def paths(S,P,limit):
 Q=deque([([(w,c)],[],e)for w,c,e in S if P.get(w,c)==c]);out={};seen=set()
 while Q:
  path,ed,contact=Q.popleft();s,z=path[-1]
  if s in P and P[s]==z:
   sig=tuple(sorted(path));out.setdefault(sig,(path,ed,contact));continue
  if len(ed)>=limit:continue
  for t,d,e in edges(s):
   if t in {x for x,z in path}:continue
   for z1 in options(z,d):
    if t in P and P[t]!=z1:continue
    p=path+[(t,z1)];sig=(t,z1,tuple(sorted(p)))
    if sig in seen:continue
    seen.add(sig);Q.append((p,ed+[e],contact))
 return list(out.values())
def solve(N,lim):
 T=[t for t in product((1,2),repeat=N-2)if set(t)=={1,2}];S=[starts(t)for t in T]
 print(N,'choices',[len(s)for s in S], 'paths',[len(paths(s,{},lim))for s in S],flush=True)
 def rec(todo,P,A):
  if not todo:return A
  Q=[]
  for j in todo:Q.append((len(paths(S[j],P,lim)),j))
  Q=[x for x in Q if x[0]>0]
  if not Q:return None
  n,j=min(Q)
  if not n:return None
  for p,e,c in sorted(paths(S[j],P,lim),key=lambda v:len(v[1])):
   P1=dict(P);P1.update(p)
   r=rec([i for i in todo if i!=j],P1,A+[(j,p,e,c)])
   if r:return r
  return None
 A=None
 for w,c,e in S[0]:
  A=rec(list(range(1,len(T))),{w:c},[(0,[(w,c)],[],e)])
  if A:break
 if A:print('SOLVED',N,'depth',lim,A,flush=True);json.dump({'N':N,'T':T,'paths':A},open(f'agent-k7-small-core-connected-{N}.json','w'))
 return A
if __name__=='__main__':
 for N in(4,5):
  for lim in(0,1,2,3):
   if solve(N,lim):break
