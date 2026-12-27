from collections import Counter
from itertools import product
from pathlib import Path
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

def read(name,T):
 it=iter(map(int,Path(name).read_text().split()));R=next(it);L=[]
 for root in range(R):
  g=next(it);M=tuple(next(it)for _ in range(T));O={}
  for k in range(11):
   for ga in (0,1):
    O[k,ga]=[tuple(next(it)for _ in range(T))for _ in range(next(it))]
  L.append((g,M,O))
 assert next(it,None) is None
 return L
def build(M,O,chars,g):
 T=len(M);n=len(chars);C=Counter((x.bit_count(),(x&g).bit_count()%2)for x in chars if x)
 names=[(k,ga,v)for (k,ga),cnt in C.items()for v in O[k,ga]]
 E=[];rhs=[];G=[];h=[]
 def eq(fn,b):E.append([fn(k,v)for k,ga,v in names]);rhs.append(b-fn(0,M))
 def ub(fn,b):G.append([fn(k,v)for k,ga,v in names]);h.append(b-fn(0,M))
 for (k,ga),c in C.items():E.append([int((u,w)==(k,ga))for u,w,v in names]);rhs.append(c)
 for i in (2,3) if T==4 else (2,3,6,7):eq(lambda k,v:v[i]**2,n*M[i])
 for i in (2,) if T==4 else (2,6):eq(lambda k,v:v[i]*v[i+1],0)
 # D and S in the same h0 slice are disjoint, and actual origin is in D.
 for i in (2,3):
  eq(lambda k,v:(10-2*k)*v[i],0)
  eq(lambda k,v:v[i],0)
 for i in (0,1):
  eq(lambda k,v:v[i],0)
  # U_i(q)^2 + U_i(q) m_DD(q) <= 9 U_i(q).
  ub(lambda k,v:2*v[i]**2+v[i]*((10-2*k)**2-10),2*n*9*M[i])
 if T==8:
  for i in (4,5):ub(lambda k,v:v[i]**2,n*9*M[i])
 caps=[C[k,ga]for k,ga,v in names];return np.array(E,dtype=np.int64),np.array(rhs,dtype=np.int64),np.array(G,dtype=np.int64),np.array(h,dtype=np.int64),caps
def run(E,b,G,h,caps):
 if not caps:return ('noopts',None)
 sc=np.maximum(1,np.max(abs(E),axis=1));gs=np.maximum(1,np.max(abs(G),axis=1));L=E/sc[:,None];B=b/sc;U=G/gs[:,None];H=h/gs
 l=linprog(np.zeros(len(caps)),A_eq=L,b_eq=B,A_ub=U,b_ub=H,bounds=list(zip(np.zeros(len(caps)),caps)),method='highs')
 if not l.success:return('LP'+str(l.status),None)
 # only floating screening; negative LP results require rational replay
 return ('LIVE',None)
if __name__=='__main__':
 import sys
 dim=int(sys.argv[1])
 if dim==9:
  L=read('a50-t10-rank9-twosided-max-options.in',4)
  for r,(gh,M,O)in enumerate(L):
   for a in range(0,11,2):
    if r==0 and a:continue
    E,b,G,h,caps=build(M,O,list(range(512)),(1<<a)-1)
    print(r,a,run(E,b,G,h,caps)[0],len(caps),flush=True)
 else:
  L=read('a50-t10-rank8-twosided-max-options.in',8)
  for r,(gh,M,O)in enumerate(L):
   G0=M[2]+M[6]-M[3]-M[7]
   for w in [4,6,8,10]:
    z=10-w;rel=((1<<w)-1)<<z;X=[x for x in range(512)if not (x&rel).bit_count()%2]
    for a,b0 in product(range(1 if gh else z+1),range(1 if gh else w//2+1)):
     if (a+b0)%2 or (G0==6 and a+b0):continue
     g=((1<<a)-1)|(((1<<b0)-1)<<z)
     E,b,G,h,caps=build(M,O,X,g)
     print(r,w,a,b0,run(E,b,G,h,caps)[0],len(caps),flush=True)
