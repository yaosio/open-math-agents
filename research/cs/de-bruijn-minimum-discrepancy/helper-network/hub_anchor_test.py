from random import Random
from collections import Counter
from itertools import product
def g(w):return (sum(w)-len(w))%5
def portals(w):
 assert w[0]==3 and g(w)
 C=Counter();S=[]
 for i,a in enumerate(w[1:],1):
  C[a]+=1
  if C[a]>2:S.append(i)
 for i in S:
  y=(w[i]-g(w))%5
  if y in (0,1,2):yield [w,w[:i]+(y,)+w[i+1:]];return
 for i,j in zip(S,S[1:]+S[:1]):
  x,y=w[i],w[j]
  a,b=next((a,b)for a,b in product(range(3),repeat=2)if (a+b-x-y+g(w))%5==0)
  assert a!=x and b!=y
  u=w[:i]+(a,)+w[i+1:];v=u[:j]+(b,)+u[j+1:]
  yield [w,u,v]
def test():
 R=Random(42);C=Counter()
 for N in(10,20,30,50,100):
  for _ in range(1000):
   Tail=[0,0,1,1,2,2]+[R.randrange(3)for i in range(N-7)];R.shuffle(Tail);w=(3,)+tuple(Tail)
   if not g(w):continue
   P=list(portals(w))
   assert all(not g(p[-1])and all(min(z.count(a)for a in(0,1,2))>=2 for z in p)for p in P)
   assert all(sum(a!=b for a,b in zip(x,y))==1 for p in P for x,y in zip(p,p[1:]))
   if len(P)>1:assert len({p[1]for p in P})==N-7
   C['direct'if len(P)==1 else'disjoint']+=1
  for s in range(2*(N-7)-4):
   L=N-7;x=int(s>2*(L-3));r=s-x
   T=[0,0,1,1,2,2]+[0,0,x]+[2]*(r//2)+([1]if r%2 else [])+[0]*(L-3-(r+1)//2)
   assert len(T)==N-1 and sum(T)==s+6
   T[6]=2;T[7]=2;T[8]+=1
   assert sum(T)==s+11 and min(T.count(a)for a in(0,1,2))>=2
 print(C,flush=True)
if __name__=='__main__':test()
