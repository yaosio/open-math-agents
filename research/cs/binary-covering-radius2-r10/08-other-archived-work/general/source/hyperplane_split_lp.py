"""Necessary split MacWilliams LP/MILP for hypothetical difference bases.
All nonexistence claims require a separately verified integer dual.
"""
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
from fractions import Fraction
from math import gcd
def K(n,k,w):return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
def run(N,a,pat,integer=False):
 b=N-a;sl=a*b-512;vertical=comb(a,2)+comb(b,2)-511
 # actual full character magnitudes from allowed hyperplane sizes in N-set.
 allowed=set()
 for w in range(1,N):
  if w*(N-w)<512 or comb(N,2)-w*(N-w)<511:continue
  # parity cross-cover necessary condition when one of the two halves odd
  if (N-w)%2 and (N-w)*(w*(N-w)-512)<512-w:continue
  if w%2 and w*(w*(N-w)-512)<512-(N-w):continue
  allowed.add(abs(N-2*w))
 v=[(x,y) for x in range(a%2,a+1,2) for y in range(b%2,b+1,2)
    if x*y<=sl and abs(x+y) in allowed and abs(x-y) in allowed and abs(x*x+y*y-(N-2))<=2*vertical]
 if not v:return 'empty',0
 eq=[[1]*len(v),[x*x for x,y in v],[y*y for x,y in v]];rhs=[511,512*a-a*a,512*b-b*b]
 # XOR labels for even sets. pat is exact counts where square differs from original modulo16.
 if a%2==0:
  eq.append([int(x*x%16!=a*a%16) for x,y in v]);rhs.append(pat[0])
 if b%2==0:
  eq.append([int(y*y%16!=b*b%16) for x,y in v]);rhs.append(pat[1])
 if a%2==b%2==0:
  eq.append([int(x*x%16!=a*a%16 and y*y%16!=b*b%16) for x,y in v]);rhs.append(pat[2])
 # Split dual enumerator has numerator 4 times sum of K_a K_b, for even dual indices.
 # At the 0 character, K_i(a,0)=binom(a,i).
 ub=[];ur=[]
 for i in range(0,a+1,2):
  for j in range(0,b+1,2):
   r=[-K(a,i,(a-x)//2)*K(b,j,(b-y)//2) for x,y in v]
   c=comb(a,i)*comb(b,j)
   if (i,j) in ((2,0),(0,2)):
    eq.append(r);rhs.append(c)
   else:
    ub.append(r);ur.append(c)
 # exact fourth moment bound using aggregate internal pairs m_h<=mcap:
 # sum over chi of (X²+Y²)^2=512*(N²+4 sum m_h²) <=512*(N²+4 mcap*(C(a,2)+C(b,2))).
 mcap={48:9,49:11,50:13}.get(N,13)
 ub.append([(x*x+y*y)**2 for x,y in v]);ur.append(512*(N*N+4*mcap*(comb(a,2)+comb(b,2)))-(a*a+b*b)**2)
 # normalize row scales for LP solve, exact norms retained for validation later.
 E=np.array(eq,dtype=float);B=np.array(rhs,dtype=float);G=np.array(ub,dtype=float);h=np.array(ur,dtype=float)
 ES=np.maximum(np.max(np.abs(E),axis=1),np.abs(B));GS=np.maximum(np.max(np.abs(G),axis=1),np.abs(h));ES[ES==0]=1;GS[GS==0]=1
 lp=linprog(np.zeros(len(v)),A_eq=E/ES[:,None],b_eq=B/ES,A_ub=G/GS[:,None],b_ub=h/GS,bounds=(0,None),method='highs')
 if not lp.success:return 'LP infeasible' if lp.status==2 else str(lp.message),len(v)
 if not integer:return 'LP feasible',len(v)
 m=milp(np.zeros(len(v)),integrality=np.ones(len(v)),bounds=Bounds(0,511),constraints=[LinearConstraint(E/ES[:,None],B/ES,B/ES),LinearConstraint(G/GS[:,None],-np.inf,h/GS)],options={'time_limit':2})
 if m.x is not None:
  z=[round(float(x)) for x in m.x]
  ok=all(sum(u*w for u,w in zip(row,z))==c for row,c in zip(eq,rhs)) and all(sum(u*w for u,w in zip(row,z))<=c for row,c in zip(ub,ur))
  return 'integral exact' if ok else 'integer numeric unverified',len(v)
 return 'MILP status '+str(m.status),len(v)
if __name__=='__main__':
 import sys
 for N in ((48,) if "--48" in sys.argv else (48,49,50)):
  for a in (range(16,20) if "--small" in sys.argv else range(16,N//2+1)):
   if a*(N-a)<512 or (N-a)%2 and (N-a)*(a*(N-a)-512)<512-a or a%2 and a*(a*(N-a)-512)<512-(N-a):continue
   cases=[(0,0,0)] if a%2 and (N-a)%2 else [(0,0,0),(256,0,0),(0,256,0),(256,256,128),(256,256,256)] if a%2==(N-a)%2==0 else [(0,0,0),(256,256,0)]
   for p in cases:
    print(N,a,N-a,p,run(N,a,p,'--milp' in sys.argv),flush=True)
