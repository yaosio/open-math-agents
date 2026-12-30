from itertools import product,permutations
from collections import Counter
V=list(product(range(3),repeat=4));I={v:i for i,v in enumerate(V)}
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V]
B=[sum(1<<j for j,y in enumerate(V) if D(x,y)==4) for x in V]
P2=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
FULL=(1<<81)-1
def bits(S):
 while S:
  z=S&-S;S^=z;yield z.bit_length()-1
def enum(P,k,S=0):
 if k==0:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from enum(P&A[i],k-1,S|b)
def e4(S):return sum((S&B[i]).bit_count() for i in bits(S))//2
f=[0,0,1,3,2,2,3,0,0,0];M={}
for n in range(1,10):
 todo=set(enum(A[0],n-1,1));reps=[]
 while todo:
  S=min(todo);W=[V[i] for i in bits(S)]
  orb={sum(1<<I[tuple((s*(w[j]-o[j]))%3 for s,j in zip(sign,pi))] for w in W) for o in W for pi in permutations(range(4)) for sign in product((1,2),repeat=4)}
  assert orb<=todo;todo-=orb;reps.append(S)
 print('center orbit count',n,len(reps),flush=True)
 for S in reps:
  P=FULL
  for i in bits(S):P&=P2[i]
  es=e4(S)
  def dfs(P,X,k,e):
   M[n,k]=max(M.get((n,k),-1),es+e)
   if k==n:return
   while P:
    b=P&-P;P^=b;i=b.bit_length()-1;dfs(P&A[i],X|b,k+1,e+(X&B[i]).bit_count())
  dfs(P,0,0,0)
for (n,k),m in sorted(M.items()):
 assert m<=f[n]+f[k]
 print('bound',n,k,m,'gap',f[n]+f[k]-m)
