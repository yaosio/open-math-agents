"""Exact replayable linear Farkas cuts for averaged difference-lift boxes.
Use floating LP only to discover integer witnesses. The verification path
requires only graph enumeration, integer inequalities and finite metrics.
"""
from agent_difference_presolve import *
from collections import Counter
import json,sys,time

def exact_graph(k,v,anchor=False):
 # Duplicate graph code here without SciPy, independent of solver.
 lo,hi=bounds(v,k);O=(0,)*k;Q=[O];G={};seen={O};rev=defaultdict(set)
 for H in Q:
  E=[]
  for a in range(k):
   T=tuple(H[b]+int(a==b)-int(a==0)for b in range(k))
   if all(lo[a][b]<=T[a]-T[b]<=hi[a][b]for a in range(k)for b in range(k)):
    E.append((a,T));rev[T].add(H)
    if T not in seen:seen.add(T);Q.append(T)
  G[H]=E
 back={O};Q=[O]
 for H in Q:
  for T in rev[H]:
   if T not in back:back.add(T);Q.append(T)
 vertices=set();arcs=[]
 for H in Q:
  for a,X in G[H]:
   if X not in back:continue
   for b,Y in G[X]:
    if Y not in back:continue
    for c,Z in G[Y]:
     if Z not in back:continue
     s=(H,a,b);t=(X,b,c);l=((b-a)%k)*k+(c-b)%k
     if anchor and l==0 and s!=(O,0,0):continue
     vertices.update([s,t]);arcs.append((s,t,l))
 V={x:i for i,x in enumerate(sorted(vertices))}
 return len(Q),V,arcs

def rounded_metrics(k):
 seen=set()
 for v in metrics(k):
  lo,hi=bounds(v,k);key=tuple(map(tuple,lo)),tuple(map(tuple,hi))
  if key not in seen:
   yield v
   seen.add(key)

def verify(k,v,Y,anchor=False):
 _,V,E=exact_graph(k,v,anchor)
 return len(Y)==len(V)+k*k and all(isinstance(x,int)for x in Y) and sum(Y[len(V):])<0 and all(Y[V[s]]-Y[V[t]]+Y[len(V)+l]>=0 for s,t,l in E)

def discover(k,anchor=False):
 from scipy.optimize import linprog
 from scipy.sparse import coo_matrix
 import numpy as np
 out=[];R=[];C=Counter();start=time.monotonic()
 for v in rounded_metrics(k):
  h,V,E=exact_graph(k,v,anchor);m=len(E);n=len(V)+k*k
  rows=[];cols=[];data=[]
  for i,(s,t,l)in enumerate(E):
   rows.extend((V[s],V[t],len(V)+l));cols.extend((i,i,i));data.extend((1,-1,1))
  A=coo_matrix((data,(rows,cols)),shape=(n,m)).tocsc()
  b=np.asarray([0]*len(V)+[1]*(k*k))
  if not E:
   Y=[0]*len(V)+[-1]*k*k;assert verify(k,v,Y,anchor);out.append([v,Y]);C['certified']+=1;continue
  res=linprog(np.zeros(m),A_eq=A,b_eq=b,bounds=(0,None),method='highs',options={'time_limit':2.0})
  if res.status!=2:
   C['not refuted']+=1;R.append(v);continue
  r=linprog(np.zeros(n),A_ub=-A.T,b_ub=np.zeros(m),A_eq=b[None,:],b_eq=[-1],bounds=[(None,None)]*n,method='highs',options={'time_limit':2.0})
  found=None
  if r.x is not None:
   for scale in (100,1000,10000,100000):
    Y=[round(float(x)*scale)for x in r.x]
    deficit=max(0,max(-Y[V[s]]+Y[V[t]]-Y[len(V)+l]for s,t,l in E));Y[len(V):]=[a+deficit for a in Y[len(V):]]
    if verify(k,v,Y,anchor):found=Y;break
  if found is not None:C['certified']+=1;out.append([v,found])
  else:C['no exact witness']+=1;R.append(v)
 print(k,C,'seconds',round(time.monotonic()-start,3),'survivors',R,flush=True)
 json.dump({'k':k,'anchor':anchor,'cuts':out,'survivors':R},open(f'agent-difference-lp-audit-{k}'+('-anchor' if anchor else '')+'.json','w'),separators=(',',':'))
def replay(f):
 d=json.load(open(f));k=d['k'];anchor=d.get('anchor',False);cut={tuple(v):Y for v,Y in d['cuts']};R=set(map(tuple,d['survivors']))
 assert set(cut).isdisjoint(R)
 assert set(map(tuple,rounded_metrics(k)))==set(cut)|R
 assert all(verify(k,v,Y,anchor)for v,Y in cut.items())
 print('EXACT',k,'cuts',len(cut),'survivors',len(R))
if __name__=='__main__':
 if sys.argv[1]=='replay':replay(sys.argv[2])
 else:discover(int(sys.argv[1]),bool(int(sys.argv[2])) if len(sys.argv)>2 else False)
