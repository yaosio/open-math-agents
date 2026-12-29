"""Independent exact replay of all pair-marginal tables needed at E3=772.
Enumerate occupancy arrays via sum and lift-excess budget; use centered coordinates directly.
"""
from pathlib import Path
from collections import defaultdict
import sys
P=Path('../scratch-cache');M=max(map(int,sys.argv[1:] or ['2']));T=[set() for _ in range(M+1)]
allowed=[]
for n in range(28):
 q,r=divmod(n,3);v=(3-r)*q*q+r*(q+1)**2-7*n+36;assert v>=0 and v%2==0
 if v//2<=M:allowed.append((n,v//2))
lo=allowed[0][0];hi=allowed[-1][0]
def norm(v):a,b,c=v;return ((a-b)**2+(b-c)**2+(c-a)**2)//2
n=[0]*9
count=0
def dfs(j,total,r):
 global count
 if j==9:
  if total!=100:return
  count+=1;row=[sum(n[3*i:3*i+3]) for i in range(3)];col=[sum(n[i::3]) for i in range(3)];h,k=norm(row),norm(col);assert (h-1)%3==(k-1)%3==0
  s=sum(i*x for i,x in enumerate(row))%3;t=sum(i*x for i,x in enumerate(col))%3;off=int(sum((i-s)*(j-t)*n[3*i+j] for i in range(3) for j in range(3))%3!=0)
  a,b=sorted(((h-1)//3,(k-1)//3));f=9*sum(x*x for x in n)-10004-2*(h+k);assert f>=0 and f%6==0
  T[r].add((a,b,r,off,f//6));return
 for x,c in allowed:
  if c+r>M or total+x+lo*(8-j)>100 or total+x+hi*(8-j)<100:continue
  n[j]=x;dfs(j+1,total+x,r+c)
dfs(0,0,0)
S=set()
for r,t in enumerate(T):
 S|=t;actual={tuple(map(int,l.split())) for l in (P/f'pair-marginal-quadratic-{r}.txt').read_text().splitlines()};assert S==actual,(r,len(S),len(actual));print('verified r cap',r,'entries',len(S),flush=True)
print('all arrays',count)
