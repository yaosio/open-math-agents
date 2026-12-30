"""Use weighted dual deficits, not just all-or-nothing coverage.
For any 100-code C, sum(deficits of selected words) >= 100*scale-upper
+ sum(excess covers of selected words). If a compatible fixed set B
blocks most deficient words and the remaining deficits have maximum
compatible weight less than this gap (including B's fixed surplus),
B is globally forbidden. Exact small bitset weighted threshold check;
unknown never prunes. Iterate deletions k<=3.
"""
import sys,json,itertools as I
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import rows,K,N,ALL,bits,blocked
A=[ALL^(k|(1<<i)) for i,k in enumerate(K)]
def check(P,w,gap,cap=50000):
 nodes=0
 def go(P,g):
  nonlocal nodes
  nodes+=1
  if nodes>cap:raise TimeoutError
  if g<=0:return True
  if sum(w[i] for i in bits(P))<g:return False
  while P:
   v=max(bits(P),key=lambda x:w[x]);P^=1<<v
   if w[v]>=g or go(P&A[v],g-w[v]):return True
   if sum(w[i] for i in bits(P))<g:return False
  return False
 try:return go(P,gap),nodes
 except TimeoutError:return None,nodes
def scan(S,D,w,excess,base):
 n=len(S);tried=nodes=0
 for k in range(1,4):
  for T in I.combinations(S,k):
   B=[v for v in S if v not in T];P=D&~blocked(B)
   g=base+sum(excess[i] for i in B)
   ok,nv=check(P,w,g);nodes+=nv;tried+=1
   if ok is False:return B,T,P.bit_count(),g,tried,nodes
 return None,(),0,0,tried,nodes
F=json.load(open(sys.argv[1]));res=[]
for j,r in enumerate(F):
 S=r['words'];old=len(S);c=[0]*N
 for i,v in r['dual']:
  for x in rows[i]:c[x]+=v
 w=[max(0,r['scale']-v) for v in c];e=[max(0,v-r['scale']) for v in c];D=sum(1<<i for i,v in enumerate(w) if v);base=100*r['scale']-r['upper'];steps=[]
 while True:
  B,T,n,g,tried,nodes=scan(S,D,w,e,base)
  print(j,'size',len(S),'removed',T,'resid',n,'gap',g,'tests',tried,'nodes',nodes,flush=True)
  if B is None:break
  S=B;steps.append(dict(removed=T,deficient_pool=n,gap=g))
 res.append(dict(dual=j,initial=old,words=S,steps=steps))
 Path(sys.argv[2]).write_text(json.dumps(res))
