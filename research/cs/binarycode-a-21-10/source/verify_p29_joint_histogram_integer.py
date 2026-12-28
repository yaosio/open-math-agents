# Independent exact replay of all integer branch boxes for a fixed graph.
from pathlib import Path
from itertools import combinations
import json,sys
p=Path(sys.argv[1]);idx=int(sys.argv[2]);pat=Path(sys.argv[3]);c=Path(sys.argv[4])
g=p.read_bytes().splitlines()[idx];n=23;assert g[0]-63==21;adj=[set()for _ in range(n)];k=0
for j in range(1,21):
 for i in range(j):
  if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
  k+=1
x=json.loads(c.read_text());assert x['result']=='closed';W=x['patterns'];raw=next(list(map(int,l.split()))[2:]for l in pat.read_text().splitlines()if int(l.split()[0])==idx)
check=[]
for rawmask in raw:
 for w in (rawmask,rawmask^((1<<21)-1)):
  for e in range(4):
   v=w|(e<<21);k=v.bit_count()
   if k%2==0 and 132-k*(23-k)<=8:check.append(v)
assert sorted(set(check))==sorted(W)
edges=[(i,j)for i,j in combinations(range(n),2)if j in adj[i]];allowed=[(i,j)for i,j in combinations(range(n),2)if j not in adj[i]and not adj[i]&adj[j] and (i,j)!=(21,22)];m=len(W);h=len(allowed);d=m+3*h+2;aid={pair:i for i,pair in enumerate(allowed)};rows=[[1]*m+[0]*(3*h+2)];rhs=[21]
for k in range(h):
 row=[0]*d;row[m+k]=row[m+h+k]=row[m+2*h+k]=1;rows.append(row);rhs.append(1)
row=[0]*d
for k in range(h):row[m+h+k]=1
row[-2]=-1;rows.append(row);rhs.append(13)
row=[0]*d
for k in range(h):row[m+k]=1;row[m+h+k]=2
row[-1]=1;rows.append(row);rhs.append(30)
for i,j in combinations(range(n),2):
 row=[(w>>i^w>>j)&1 for w in W]+[0]*(3*h+2)
 if (i,j)in aid:
  k=aid[i,j];row[m+k]=-2;row[m+h+k]=-4
 rows.append(row);rhs.append(18 if (i,j)==(21,22) else 16 if (i,j)in edges else 10)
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
assert cover(boxes,[0]*len(rows[0]),[21]*m+[1]*(3*h)+[h,30])
print('VERIFIED graph',idx,'patterns',m,'integer boxes',len(boxes))

