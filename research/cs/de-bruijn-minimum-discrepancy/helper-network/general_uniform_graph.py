"""Exact first-letter-zero quotient graph for arbitrary order n on constant
interior uniform-contact metric. Each edge carries difference label and
phase voltage. Unlike height-only quotient, labeled contexts act freely
under rotation even if some heights have short periods.
"""
import itertools,time,sys
from collections import Counter
def heights(k,n,c):
 S=n-2*c
 def recur(p,mn,mx):
  if len(p)==k:yield p;return
  for x in range(mx-c,mn+S+c+1):
   yield from recur(p+(x,),min(mn,x),max(mx,x))
 yield from recur((0,),0,0)
def build(k,n,c,anchor=True):
 S=n-2*c;H=list(heights(k,n,c));Hs=set(H);G={}
 def step(p,a):
  return tuple(x+int(a==0)-int(i==a)for i,x in enumerate(p))
 for p in H:G[p]=[(a,q)for a in range(k)if (q:=step(p,a))in Hs]
 def rotate(p,r):
  return tuple(p[(r+i)%k]-p[r]+(S if r+i>=k else 0)for i in range(k))
 V=set();E=[]
 root=((0,)+(-c,)*(k-1),(0,)*(n-1))
 def go(start,p1,p,w):
  if len(w)==n:
   a1=w[1];s=(start,w[:-1])
   t=(rotate(p1,a1),tuple((a-a1)%k for a in w[1:]))
   label=0
   for a,b in zip(w,w[1:]):label=label*k+(b-a)%k
   if not (anchor and label==0 and s!=root):
    V.update((s,t));E.append((s,t,label,a1))
   return
  for a,q in G[p]:go(start,p1,q,w+(a,))
 for p in H:
  q=step(p,0)
  if q in Hs:go(p,q,q,(0,))
 V={x:i for i,x in enumerate(sorted(V))}
 return len(H),V,E,root
def lp(k,n,c):
 import numpy as np
 from scipy.optimize import linprog
 from scipy.sparse import coo_matrix
 h,V,E,root=build(k,n,c,True);L=k**(n-1);rows=[];cols=[];vals=[]
 for i,(s,t,l,w)in enumerate(E):rows.extend((V[s],V[t],len(V)+l));cols.extend((i,i,i));vals.extend((1,-1,1))
 A=coo_matrix((vals,(rows,cols)),shape=(len(V)+L,len(E))).tocsc()
 rhs=np.array([0]*len(V)+[1]*L)
 r=linprog(np.zeros(len(E)),A_eq=A,b_eq=rhs,bounds=(0,None),method='highs',options={'time_limit':10})
 print('LP',k,n,c,h,len(V),len(E),r.status,r.message,flush=True)
 if r.status==2:
  z=linprog(np.zeros(len(rhs)),A_ub=-A.T,b_ub=np.zeros(len(E)),A_eq=rhs[None,:],b_eq=[-1],bounds=[(None,None)]*len(rhs),method='highs',options={'time_limit':10})
  if z.x is not None:
   for scale in (100,1000,10000,100000):
    Y=[round(float(x)*scale)for x in z.x];de=max(0,max(-Y[V[s]]+Y[V[t]]-Y[len(V)+l]for s,t,l,w in E));Y[len(V):]=[x+de for x in Y[len(V):]]
    if sum(Y[len(V):])<0 and all(Y[V[s]]-Y[V[t]]+Y[len(V)+l]>=0 for s,t,l,w in E):
     import json
     json.dump({'k':k,'n':n,'c':c,'Y':Y},open(f'general-uniform-lp-{k}-{n}-{c}.json','w'));print('EXACT FARKAS',sum(Y[len(V):]),flush=True);break
if __name__=='__main__':
 from general_uniform_path_count import count
 for k,n,c in ((5,3,1),(6,3,1),(6,4,1),(7,4,1),(6,4,2)):
  t=time.monotonic();h,V,E,root=build(k,n,c,False)
  print('graph',k,n,c,h,len(V),len(E),round(time.monotonic()-t,3),flush=True)
  assert len(V)==count(k,n,c,n-1)and len(E)==count(k,n,c,n)
 for k,n,c in ((6,4,1),(7,4,1),(6,4,2)):
  lp(k,n,c)
