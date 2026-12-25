"""Independent implementation of the forward/reverse regression cube
Hamming-discount cut described in public LTS note #3115289 by brownjasonlee.
For any specified labelled geodesic, exclude every action whose enabled edge
violates the resulting prefix/suffix upper-distance concatenation bound.
"""
from rank_sat import BASE,bfs
import collections,random
def path_from(A,n,g=None):
 d,far,par=bfs(n,A);g=far if g is None else g;path=[];u=g
 while u:
  v,p,e=par[u];path.append((v,u,p,e));u=v
 return list(reversed(path))
def full_lits(n,u):return sum(1<<(2*i+(u>>i&1))for i in range(n))
def cube_states(n,R):
 mask=sum(1<<(i//2)for i in range(2*n)if R>>i&1);bits=sum(1<<(i//2)for i in range(1,2*n,2)if R>>i&1)
 holes=((1<<n)-1)^mask;z=holes
 while True:
  yield bits|z
  if z==0:break
  z=(z-1)&holes
def bounds(n,path):
 L=len(path);X=[0]+[v for u,v,p,e in path];U=[full_lits(n,0)];V=[0]*(L+1);V[L]=full_lits(n,X[-1])
 for u,v,p,e in path:
  r=U[-1]&~(1<<(e^1))
  # Opposite-effect condition on own variable is effective-unconditional:
  # when its effect is already true we skip the write.
  if p//2!=e//2:r|=1<<p
  U.append(r)
 for i in range(L-1,-1,-1):
  u,v,p,e=path[i];r=V[i+1]&~(1<<e)
  if p//2!=e//2:r|=1<<p
  V[i]=r
 N=1<<n;F=[None]*N;B=[None]*N
 for i,x in enumerate(X):
  for s in cube_states(n,U[i]):
   val=i-(s^x).bit_count();assert val>=0
   F[s]=val if F[s]is None else min(F[s],val)
  for s in cube_states(n,V[i]):
   val=i+(s^x).bit_count();assert val<=L
   B[s]=val if B[s]is None else max(B[s],val)
 return F,B
def allowed(n,F,B):
 A=[]
 for p in range(2*n):
  for e in range(2*n):
   if p==e:continue
   good=True
   for s in range(1<<n):
    if F[s]is None or(s>>(p//2)&1)!=p%2 or(s>>(e//2)&1)==e%2:continue
    v=s^(1<<(e//2))
    if B[v]is not None and B[v]>F[s]+1:good=False;break
   if good:A.append((p,e))
 return set(A)
def reverse_dist(n,A,g):
 d={g:0};q=collections.deque([g])
 while q:
  u=q.popleft()
  for p,e in A:
   if(u>>(e//2)&1)!=e%2:continue
   v=u^(1<<(e//2))
   if(v>>(p//2)&1)!=p%2:continue
   if v not in d:d[v]=d[u]+1;q.append(v)
 return d
def check(n,A,g=None):
 d,far,_=bfs(n,A);g=far if g is None else g
 path=path_from(A,n,g);L=len(path);F,B=bounds(n,path);z=reverse_dist(n,A,g)
 for s in range(1<<n):
  if F[s]is not None:assert s in d and d[s]<=F[s],(A,path,F,s)
  if B[s]is not None:assert s in z and z[s]<=L-B[s],(A,path,B,s)
 allow=allowed(n,F,B);assert A<=allow,(A-allow)
 return len(allow),sum(x is not None for x in F),sum(x is not None for x in B),L
if __name__=='__main__':
 print('paper50 allowed/prefix coverage/suffix coverage/L',check(7,BASE),flush=True)
 for line in open('lift-high49.txt'):
  a={tuple(map(int,z.split(',')))for z in line.split()};print('seed49',check(7,a),flush=True)
 rng=random.Random(86);count=0
 for n in range(2,8):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  for _ in range(100):
   A={x for x in U if rng.random()<rng.uniform(.02,.4)};check(n,A);count+=1
 print('verified cube upper distance and allowed-action soundness on',count,'random tasks')
