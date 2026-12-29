from itertools import product,permutations
import json
T=list(product(range(3),repeat=4));ti={y:i for i,y in enumerate(T)};D=[[sum(a!=b for a,b in zip(x,y)) for y in T] for x in T]
N=[{j for j in range(81) if D[i][j]==1} for i in range(81)]
base=[(a,b,(a+b)%3,(a-b)%3) for a,b in product(range(3),repeat=2)]
PC={tuple(sorted(ti[tuple((x[j]*s+c)%3 for j,s,c in zip(p,u,v))] for x in base)) for p in permutations(range(4)) for u in product((1,2),repeat=4) for v in T}
assert len(PC)==72
for q in PC:
 assert len(q)==9 and all(sum(i==y or i in N[y] for y in q)==1 for i in range(81))
print('perfect codes',len(PC))
Q=json.load(open('/tmp/a373-full33-fixed-classes.json'))
def perfect(S):return all(sum(3 if i in S else int(i==0) for i in C)<=23 for C in PC)
def empty(S):return all(len(N[i]&S)<=7 for i in range(81) if i not in S and i!=0)
def local(S):return all(7*(3 if i in S else int(i==0))+sum(3 if j in S else int(j==0) for j in N[i])<=27 for i in range(81))
for n,p in [('perfect',perfect),('empty seven',empty),('all local',local),('combined',lambda S:perfect(S) and empty(S) and local(S))]:
 print(n,sum(p(set(s)) for s in Q))
