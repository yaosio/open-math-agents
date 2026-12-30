from itertools import product,combinations
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
F=(1<<81)-1;S=sum(1<<i for i in [0,13,32,51,71,73])
def bits(s):
 while s:b=s&-s;s-=b;yield b.bit_length()-1
def en(P,k,S=0):
 if not k:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from en(P&A[i],k-1,S|b)
def adj(s):
 p=F
 for i in bits(s):p&=B[i]
 return p
for t,expected in [((6,6,5,6,6),[1,2,24,24,0]),((6,5,6,6,6),[1,18,36,24,0])]:
 counts=[0]*5
 def dfs(i,used,prev):
  counts[i-1]+=1
  if i==5:return
  for s in en(adj(prev)&~used,t[i]):dfs(i+1,used|s,s)
 dfs(1,S,S)
 assert counts==expected
 print(t,counts)
# Exhaustive geometrical templates; threshold5 can be at interior1,2,3.
P=list(product(range(3),repeat=3));N=[[j for j,q in enumerate(P) if D(p,q)==1] for p in P]
bad=set()
def walk(path):
 if len(path)==5:
  for low in (1,2,3):
   bad.add((path[low],tuple(sorted(path[:low]+path[low+1:]))))
  return
 for v in N[path[-1]]:
  if v not in path and all(D(P[v],P[j])<=2 for j in path):walk(path+[v])
for i in range(27):walk([i])
print('five-path forbidden threshold masks',len(bad))
for i,a in sorted(bad):print('bad',i,*a)
