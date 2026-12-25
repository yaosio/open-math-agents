import json,collections,itertools
from pathlib import Path
z=json.load(open('involution-best.json'));O=z['orbits'];p=z['permutation'];n=len(p)
a=list(map(int,Path('best-17001.txt').read_text().split()));E={tuple(sorted((x,y)))for x,y in zip(a[2::2],a[3::2])}
def edge(x,y):return tuple(sorted((x,y)))in E
m=len(O);M=[[0]*m for _ in range(m)]
for i,X in enumerate(O):
 for j,Y in enumerate(O):
  M[i][j]=sum(edge(X[0],y)for y in Y)
assert all(sum(r)==8 for r in M)
bad=[];fixed=[i for i,x in enumerate(O)if len(x)==1];pair=[i for i,x in enumerate(O)if len(x)==2]
for i in pair:
 if not M[i][i] and not any(M[i][f]for f in fixed) and not any(M[i][j]==2 for j in pair if i!=j):bad.append(('antipodal',i))
for i,j in itertools.combinations(pair,2):
 if any(M[i][f]and M[j][f]for f in fixed):continue
 paths=M[i][j]+sum(M[i][k]*M[k][j]for k in pair)
 if paths<2:bad.append(('cross',i,j,paths))
for i in fixed:
 for j in range(m):
  if j==i or (len(O[j])==1 and j<i):continue
  if not(M[i][j]or any(M[i][k]and M[k][j]for k in range(m))):bad.append(('fixed',i,j))
print('fixed',len(fixed),'pair',len(pair),'quotient necessary deficits',bad)
print('rungs',[i for i in pair if M[i][i]],'double edges',[(i,j)for i,j in itertools.combinations(pair,2)if M[i][j]==2])
json.dump({'orbits':O,'permutation':p,'M':M},open('involution-quotient.json','w'))
