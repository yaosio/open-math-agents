# Independent exact replay of all integer branch boxes for a fixed graph.
from pathlib import Path
from itertools import combinations
import json,sys
p=Path(sys.argv[1]);idx=int(sys.argv[2]);pat=Path(sys.argv[3]);c=Path(sys.argv[4])
g=p.read_bytes().splitlines()[idx];n=g[0]-63;adj=[set()for _ in range(n)];k=0
for j in range(1,n):
 for i in range(j):
  if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
  k+=1
x=json.loads(c.read_text());assert x['result']=='closed';W=x['patterns'];check=next(list(map(int,l.split()))[2:]for l in pat.read_text().splitlines()if int(l.split()[0])==idx);assert sorted(check)==sorted(W)
edges=[(i,j)for i,j in combinations(range(n),2)if j in adj[i]];allowed=[(i,j)for i,j in combinations(range(n),2)if j not in adj[i]and not adj[i]&adj[j]];m=len(W);aid={pair:i for i,pair in enumerate(allowed)};rows=[[1]*m+[0]*(len(allowed)+1),[n//2*(n-n//2)-w.bit_count()*(n-w.bit_count()) for w in W]+[0]*len(allowed)+[1]];rhs=[21,16]
for i,j in combinations(range(n),2):
 row=[(w>>i^w>>j)&1 for w in W]+[0]*(len(allowed)+1)
 if (i,j)in aid:row[m+aid[i,j]]=-4
 rows.append(row);rhs.append(16 if (i,j)in edges else 10)
boxes=[]
for lo,hi,alpha,margin in x['certs']:
 assert all(type(v)==int and 0<=i<len(rows)for i,v in alpha)
 coef=[sum(v*rows[i][j]for i,v in alpha)for j in range(len(rows[0]))];bval=sum(v*rhs[i]for i,v in alpha)
 lval=sum(v*(a if v>=0 else b)for v,a,b in zip(coef,lo,hi));hval=sum(v*(b if v>=0 else a)for v,a,b in zip(coef,lo,hi))
 assert margin==max(lval-bval,bval-hval)>0
 boxes.append((lo,hi))
def cover(B,lo,hi):
 if len(B)==1:return B[0]==(lo,hi)
 for j in range(len(lo)):
  for s in range(lo[j],hi[j]):
   L=[b for b in B if b[1][j]<=s];R=[b for b in B if b[0][j]>s]
   if L and R and len(L)+len(R)==len(B):
    hl=hi.copy();hl[j]=s;lr=lo.copy();lr[j]=s+1
    if cover(L,lo,hl)and cover(R,lr,hi):return True
 return False
assert cover(boxes,[0]*len(rows[0]),[21]*m+[1]*len(allowed)+[16])
print('VERIFIED graph',idx,'patterns',m,'integer boxes',len(boxes))

