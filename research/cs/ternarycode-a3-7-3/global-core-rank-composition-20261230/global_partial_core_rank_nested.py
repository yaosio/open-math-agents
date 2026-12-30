"""Combine every ancestral certified residual rank cap, not only latest.
For H split into H∩P_i and H\P_i with exact small complement clique size
a. If H∩P_i admits q appendable mutually compatible vertices in P_i,
alpha(H)<=cap_i-q+a. This preserves stronger old rank caps throughout
repeated shrink. Capped or failed certificates never imply exclusion.
"""
import sys,json
from pathlib import Path
from global_partial_core_rank_shrink import groups,elems,has,A,I
def pool(S):return groups(S).get(0,0)
def alpha(X):
 a=0
 while has(X,a+1):a+=1
 return a
def cert(H,N,caps):
 for P,cap in caps:
  Q=H&P;T=H&~P
  # complement sizes stay small for ancestry; skip larger without proof
  if T.bit_count()>20:continue
  a=alpha(T);need=cap+a-N
  if need<=0:return True
  Z=P&~Q
  for z in elems(Q):
   Z&=A[z]
   if Z.bit_count()<need:break
  if has(Z,need):return True
 return False
def screen(P,L,k,cap,caps,budget=2000):
 nodes=good=0
 def go(L,H,t):
  nonlocal nodes,good
  if t>=k+1:
   nodes+=1
   if nodes>budget or not cert(H,cap+k-t,caps):return False
   good+=1
  if t+L.bit_count()<k+1:return True
  for a in elems(L):
   L^=1<<a
   if not go(L&A[a],H&A[a],t+1):return False
  return True
 return go(L,P,0),nodes,good
def scan(S,caps,maxk=3):
 M=groups(S);P=M.get(0,0);n=len(S);tested=nodes=good=0
 for k in range(1,maxk+1):
  for T in I.combinations(range(n),k):
   b=sum(1<<i for i in T);u=b;L=0
   while u:L|=M.get(u,0);u=(u-1)&b
   tested+=1
   if not has(L,k+1):return [S[i] for i in T],L.bit_count(),tested,nodes,good
   ok,nv,cv=screen(P,L,k,99-n,caps);nodes+=nv;good+=cv
   if ok:return [S[i] for i in T],L.bit_count(),tested,nodes,good
 return [],0,tested,nodes,good
R=json.load(open(sys.argv[1]));U=json.load(open(sys.argv[2]));out=[]
for j,r in enumerate(R):
 S=sorted(U[j]['words']);init=len(S);old=r['words'];caps=[(pool(old),99-len(old))]
 if old!=S:caps.append((pool(S),99-len(S)))
 steps=[]
 while True:
  T,L,tried,nodes,good=scan(S,caps)
  print(j,'size',len(S),'removed',T,'liberated',L,'tests',tried,'nodes',nodes,'rank checks',good,flush=True)
  if not T:break
  B=[w for w in S if w not in T];steps.append(dict(removed=T,liberated=L,tests=tried,nodes=nodes,rank_checks=good));S=B;caps.append((pool(S),99-len(S)))
 out.append(dict(core=j,initial=init,size=len(S),words=S,steps=steps));Path(sys.argv[3]).write_text(json.dumps(out))
