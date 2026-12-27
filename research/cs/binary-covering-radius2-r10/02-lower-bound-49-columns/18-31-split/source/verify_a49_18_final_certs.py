"""Independent stdlib verifier, via low-degree explicit Krawtchouk formulas."""
import json,itertools,math
from pathlib import Path
def k(n,j,x):
 if j==0:return 1
 if j==1:return x
 if j==2:return (x*x-n)//2
 if j==3:return (x*x*x-(3*n-2)*x)//6
 raise ValueError(j)
def verify(O,mode):
 h=O['h'];S=O['S'];D=(46-S)//2;C=(31*S-494)//2
 counts=(18,31,S,D,C)
 dsq=sum((r//2)**2*h[r-1]for r in range(1,10));j=sum((r//2)*h[r-1]for r in range(1,10)if r%2);esq=sum(r*r*h[r-1]for r in range(1,10))
 assert sum(r*h[r-1]for r in range(1,10))==46
 assert sum(h[::2])==S
 deg=[d for d in itertools.product(range(4),repeat=5)if sum(d)<=3]
 y,z=O['cert'];assert len(y)==len(deg)+(mode=='eB');assert len(z)==8+(mode!='base')
 assert all(isinstance(x,int)and x>=0 for x in y)and all(isinstance(x,int)for x in z)
 rhs=sum(a*math.prod(math.comb(n,b)for n,b in zip(counts,d))for a,d in zip(y,deg))
 if mode=='eB':rhs+=y[-1]*(18*46-512*O['threshold'])
 bounds=[511,512*18-18**2,512*31-31**2,512*S-S**2,512*dsq-D**2,512*esq-46**2,512*j-S*D,512*(S+j)-18*C]
 if mode=='T0':bounds.append(-31)
 if mode=='eB':bounds.append(481)
 rhs+=sum(a*b for a,b in zip(z,bounds));assert rhs<0
 ntype=0
 for bwt in range(0,19,2):
  x=18-2*bwt
  for twt in range(0,32,2):
   y0=31-2*twt
   if abs(x)+abs(y0)>13 or abs(x*y0)>46:continue
   for swt in range(0,S+1,2):
    u=S-2*swt;v=(x*y0-u)//2;w=(u*y0+x)//2;E=x*y0
    if abs(v)>D or abs(w)>C or (D-v)%2 or (C-w)%2:continue
    xs=(x,y0,u,v,w)
    a=-sum(c*math.prod(k(n,j,x0)for n,j,x0 in zip(counts,d,xs))for c,d in zip(y,deg)if c)
    if mode=='eB':a-=y[-1]*x*E
    f=[1,x*x,y0*y0,u*u,v*v,E*E,u*v,x*w]
    if mode!='base':f.append(y0)
    a+=sum(c*v0 for c,v0 in zip(z,f));assert a>=0,(O,mode,x,y0,u,v,w,a)
    ntype+=1
 assert ntype>0
for mode,p in [('base','a49-18-rect-farkas-certificates.json'),('T0','a49-18-final-T0-certs.json'),('eB','a49-18-final-eB-certs.json')]:
 R=json.loads(Path(p).read_text())
 for o in R:verify(o,mode)
 print(mode,'verified',len(R))
