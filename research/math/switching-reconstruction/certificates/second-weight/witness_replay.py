"""Independent exact signed-isomorphism replay of all moment-filter survivors.
No graph-isomorphism solver, no floating point. NumPy int64 products are bounded
here by 12*16*2 and final raw signed matrix entries ±16 before division."""
import numpy as np
from pathlib import Path
H=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],dtype=np.int64)
T=np.zeros((12,12),dtype=np.int64)
T[0,0]=T[1,0]=T[2,1]=T[3,1]=T[0,2]=T[2,3]=1
T[1,2]=T[3,3]=-1
T[4:8,4:8]=H;T[8:12,8:12]=H
D=np.diag([2]*4+[1]*8)
f={}
for z in range(4):
 for a in range(3):
  for b in range(3):
   if a==b:continue
   for s in range(4):
    x=sum((3<<(2*i)) for i in range(2) if z>>i&1)
    for j in range(4):
     if H[j,a+1]*(-1 if s&1 else 1)<0:x|=1<<(4+j)
     if H[j,b+1]*(-1 if s&2 else 1)<0:x|=1<<(8+j)
    f[x]=(-1 if z.bit_count()%2 else 1)*(1 if (b-a)%3==1 else -1)
assert len(f)==96 and all(sum(f.get(x^(1<<i),0) for i in range(12))==0 for x in range(4096))
base=Path(__file__).parent
with open(base/'n12-survivors.txt') as sf, open(base/'n12-witnesses.txt') as wf:
 n=0
 while (line:=sf.readline()):
  assert line.startswith('SURVIVOR ')
  M=np.array([list(map(int,sf.readline().split())) for _ in range(12)],dtype=np.int64)
  Q=T@M@D@T.T
  assert np.all(Q%16==0);Q//=16
  assert np.array_equal(Q,Q.T) and np.array_equal(np.abs(Q),np.ones((12,12),dtype=np.int64)-np.eye(12,dtype=np.int64))
  w=wf.readline().split();assert w[0]=='W';w=list(map(int,w[1:]));n+=1
  k,x,y=w[:3];p=w[3:15];s=w[15:27];assert k==n and sorted(p)==list(range(12)) and set(s)<= {-1,1}
  ss=np.array(s,dtype=np.int64)
  assert np.array_equal(Q, Q[np.ix_(p,p)]*ss[:,None]*ss[None,:])
  assert sum((1<<p[i]) for i in range(12) if ((x>>i&1)^(s[i]<0)))==y and f[x]==-f[y]
 assert not wf.readline()
assert n==75296
print('Independent exact opposite-sign automorphism replay:',n,'passed')
