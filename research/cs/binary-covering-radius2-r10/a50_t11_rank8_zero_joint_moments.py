from itertools import product
from collections import defaultdict,Counter
import numpy as np
from scipy.optimize import milp,linprog,Bounds,LinearConstraint
def p(x):return x.bit_count()%2
def build(a,b):
 U=(1<<a)-1;V=((1<<b)-1)<<a;N=a+b
 X=[x for x in range(1<<N)if p(x&U)==0 and p(x&V)==0]
 Y=sorted({min(y,y^U,y^V,y^U^V)for y in range(1<<N)})
 assert len(X)==len(Y)==256
 Xg=defaultdict(list);Yg=defaultdict(list)
 for x in X:Xg[((x&U).bit_count(),(x&V).bit_count())].append(x)
 for y in Y:Yg[(min((y&U).bit_count(),a-(y&U).bit_count()),min((y&V).bit_count(),b-(y&V).bit_count()))].append(y)
 XX=list(Xg.values());YY=list(Yg.values());DD=Counter(min((1<<i)^(1<<j),((1<<i)^(1<<j))^U,((1<<i)^(1<<j))^V,((1<<i)^(1<<j))^U^V)for grp in (range(a),range(a,N))for i in grp for j in grp if i<j)
 # pair counts of R on each orbit; both halves at most20, h=0 or1.
 vals=[]
 for Y in YY:
  cap0=0 if Y[0]==0 else min(18,20-2*DD[Y[0]])
  cap1=20
  vals.append(list(product(range(cap0+1),range(cap1+1))))
 sig=[]
 for X in XX:
  x=X[0];k=min(x.bit_count(),11-x.bit_count());t=11-2*k
  opts=[(u*u-2*t*t-46)//2 for u in range(2,17,4)if abs((u*u-2*t*t-46)//2)<=82]
  pair=[((r+s)//2,(r-s)//2)for r,s in product(opts,opts)if (r+s-36)%4==0 and (r-s-128)%4==0 and abs(r+s)<=36 and abs(r-s)<=128]if x else [(18,64)]
  row=[]
  for Y in YY:
   k0=sum(1-2*p(u&Y[0])for u in X);assert all(sum(1-2*p(u&y)for u in X)==k0 for y in Y);row.append(k0)
  sig.append((row,pair,len(X)))
 total=sum(map(len,vals))+sum(len(q[1])for q in sig);E=np.zeros((2+len(YY)+3*len(XX)+3,total),dtype=np.int64);B=np.zeros(len(E),dtype=np.int64);caps=[];off=[];ix=0
 B[:2]=18,64
 for j,(Y,VV)in enumerate(zip(YY,vals)):
  off.append(ix);E[2+j,ix:ix+len(VV)]=1;B[2+j]=len(Y)
  for i,(u,v)in enumerate(VV):
   E[0,ix+i]=u;E[1,ix+i]=v;E[-3,ix+i]=-256*u*u;E[-2,ix+i]=-256*v*v;E[-1,ix+i]=-256*u*v
  caps += [len(Y)]*len(VV);ix+=len(VV)
 for i,(row,choices,n)in enumerate(sig):
  j=2+len(YY)+3*i;E[j,ix:ix+len(choices)]=1;B[j]=n
  for c,VV,o in zip(row,vals,off):
   for k,(u,v)in enumerate(VV):E[j+1,o+k]=c*u;E[j+2,o+k]=c*v
  for k,(u,v)in enumerate(choices):
   E[j+1,ix+k]=-u;E[j+2,ix+k]=-v;E[-3,ix+k]=u*u;E[-2,ix+k]=v*v;E[-1,ix+k]=u*v
  caps += [n]*len(choices);ix+=len(choices)
 return E,B,np.array(caps)
for a,b in [(5,5),(7,3)]:
 E,B,caps=build(a,b);sc=np.maximum(1,np.max(abs(E),axis=1));print(a,b,'shape',E.shape,flush=True)
 lp=linprog(np.zeros(E.shape[1]),A_eq=E/sc[:,None],b_eq=B/sc,bounds=list(zip(np.zeros(len(caps)),caps)),method='highs')
 print('LP',lp.status,flush=True)
 if lp.success:
  z=milp(np.zeros(E.shape[1]),integrality=np.ones(E.shape[1]),bounds=Bounds(0,caps),constraints=[LinearConstraint(E/sc[:,None],B/sc,B/sc)],options={'time_limit':30})
  print('MILP',z.status,flush=True)
  if z.x is not None:
   x=np.rint(z.x).astype(int);print('exact feasible',np.all(E@x==B),flush=True)
