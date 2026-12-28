"""Test whether all 2^n+1 Sidon sets have a nondegenerate elliptic
quadratic weight/2 form after normalization (possible global route).
Random greedy Sidon tests falsify overstrong claims, not original APN problem.
"""
import random,itertools,collections,sys
def greedy(m,rng,target):
 N=1<<m;S=[];valid=set(range(N))
 while valid and len(S)<target:
  x=rng.choice(tuple(valid));valid.remove(x)
  for i,y in enumerate(S):
   for z in S[:i]:valid.discard(x^y^z)
  S.append(x)
 return S
def sidon(S):return len({a^b for a,b in itertools.combinations(S,2)})==len(S)*(len(S)-1)//2
def norm(S):
 x=0
 for y in S:x^=y
 return [y^x for y in S]
def stats(S,m):
 S=norm(S);N=1<<m
 # weight/2 binary quadratic form for every linear functional.
 Q=[(sum((x*y!=0 and (x&y).bit_count()%2) for y in S)//2)%2 for x in range(N)]
 assert all(sum((x&y).bit_count()%2 for y in S)%2==0 for x in range(N))
 radical=[x for x in range(N) if all(Q[x^(1<<i)]^Q[x]^Q[1<<i]==0 for i in range(m))]
 return len(radical), Q.count(0)
if __name__=='__main__':
 for n in [3,4,5]:
  rng=random.Random(n);C=collections.Counter();E={}
  for i in range(500 if n<5 else 50):
   S=greedy(2*n,rng,(1<<n)+1)
   if len(S)!=(1<<n)+1:continue
   assert sidon(S)
   t=stats(S,2*n);C[t]+=1;E.setdefault(t,S)
  print('n',n,'types',C,'examples',E,flush=True)
