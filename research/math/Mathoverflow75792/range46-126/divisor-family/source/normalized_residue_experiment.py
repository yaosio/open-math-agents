"""Upper-envelope experiment on the 3-free part of expression values.
Unlike ordinary residue maxima, multiplication acts on unit cofactors even
when the original value is divisible by a large power of three.
"""
import sys,json,time,math,collections
import numpy as np
from frontier import upper
sys.set_int_max_str_digits(0)
K=117;Top=129;E=upper(Top);start=time.perf_counter()
def addCap(s):
 return max([1]+[(1+E[s+3*t-1])//3**t for t in range((Top-s)//3+1) if s+3*t>=2])
def strips(m):
 t=0
 while m%3==0:t+=1;m//=3
 return m,t
for m in map(int,sys.argv[1:]):
 A=np.zeros((K+1,m),dtype=np.int64)
 units=np.array([i for i in range(m) if i%3],dtype=np.int64)
 P=(units[:,None]*units)%m
 for k in range(K+1):
  cap=addCap(k)
  for r in units:
   v=cap-(cap-int(r))%m
   A[k,r]=max(0,v)
  for a in range(1,k//2+1):
   b=k-a;u=A[a,units];v=A[b,units]
   np.maximum.at(A[k],P.ravel(),(u[:,None]*v).ravel())
 # verify periodic tails, as a proof candidate not a certified result
 B=30;C=np.zeros((3,m),dtype=np.int64)
 for j in range(3):
  for k in range(B+j,K+1,3):
   d=3**((k-B)//3);C[j]=np.maximum(C[j],(A[k]+d-1)//d)
 def U(k):
  if k<B:return A[k]
  q,j=divmod(k-B,3);return C[j]*3**q
 for step in range(50):
  changed=0
  for a in range(1,B+3):
   for b in range(a,B+3):
    k=a+b
    if k<B:continue
    q,j=divmod(k-B,3);d=3**q
    z=np.zeros(m,dtype=np.int64);np.maximum.at(z,P.ravel(),(U(a)[units,None]*U(b)[units]).ravel());nv=np.maximum(C[j],(z+d-1)//d);changed+=int((nv>C[j]).sum());C[j]=nv
  if not changed:break
 else:raise Exception('no convergence')
 for a in range(1,B+3):
  for b in range(a,B+3):
   assert np.all((U(a)[units,None]*U(b)[units]).ravel()<=U(a+b)[P].ravel())
 # Check additive caps at ALL original k<=129, normalized residual s and factor3 valuation.
 # Need k>117 as Python ints; U periodic extension must remain exact.
 def bound(k,r):
  if k<B:return int(A[k,r])
  q,j=divmod(k-B,3);return int(C[j,r])*3**q
 for s in range(Top+1):
  cap=addCap(s)
  for r in units:
   val=cap-(cap-int(r))%m
   # Every positive normalized add result up to cap must fit this residue.
   assert val<=bound(s,int(r)),(m,s,r,val,bound(s,int(r)))
 data=json.load(open('intcomplexity/rows-light-m243b30-60-65.json'));hits=[]
 for row in data:
  u,t=strips(row['m']);k=row['k']-3*t
  if k>=0 and u>bound(k,u%m):hits.append(row['m'])
 print('mod',m,'new normalized envelope excludes exact rows',len(hits),'of',len(data),'seconds',time.perf_counter()-start,flush=True)
 json.dump({'m':m,'B':B,'small':A[:B].tolist(),'C':C.tolist(),'excluded':hits},open(f'intcomplexity/normalized-periodic-{m}-{B}.json','w'))
