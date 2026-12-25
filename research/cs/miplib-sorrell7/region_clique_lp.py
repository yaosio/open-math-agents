"""Exact rational upper bounds from LP-chosen conflict clique covers."""
import sys,itertools,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
def cliques(W):
 U=(1<<len(W))-1;A=[sum(1<<j for j,w in enumerate(W)if i!=j and bad(v,w))for i,v in enumerate(W)]
 sol=[]
 def bk(R,P,X):
  if not(P|X):sol.append(R);return
  u=max(ids(P|X),key=lambda v:(P&A[v]).bit_count())
  for v in ids(P&~A[u]):
   b=1<<v;bk(R|b,P&A[v],X&A[v]);P^=b;X|=b
 bk(0,U,0);return sol
def bound(W):
 C=cliques(W);rows=[];cols=[]
 for j,c in enumerate(C):
  for i in ids(c):rows.append(i);cols.append(j)
 A=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(W),len(C)))
 r=linprog(np.ones(len(C)),A_ub=-A,b_ub=-np.ones(len(W)),bounds=(0,None),method='highs')
 if not r.success:return len(W),None
 # exact integer-scaled cover; add residual deficits as singleton cliques.
 scale=1000000;weights=[max(0,int(np.ceil(float(x)*scale)))for x in r.x]
 cover=[0]*len(W)
 for c,w in zip(C,weights):
  if w:
   for i in ids(c):cover[i]+=w
 for i,w in enumerate(cover):
  if w<scale:C.append(1<<i);weights.append(scale-w)
 assert all(sum(w for c,w in zip(C,weights)if c>>i&1)>=scale for i in range(len(W)))
 val=sum(weights);return val//scale,(val,scale,C,weights)
if __name__=='__main__':
 a=list(map(int,Path(sys.argv[1]).read_text().split()));n,t=a[:2];p=2+n
 for j in range(t):
  l,r,m=a[p:p+3];p+=3;W=a[p:p+l];p+=l+m
  st=time.monotonic();u,cert=bound(W);print('block',l,'known',r,'rational upper',u,'LP',cert[0]/cert[1] if cert else None,'sec',time.monotonic()-st)
