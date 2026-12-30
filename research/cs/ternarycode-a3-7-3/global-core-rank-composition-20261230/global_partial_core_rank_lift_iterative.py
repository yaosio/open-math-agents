"""Fast full-deletion test using rank lifting for k<=3.
If A is the COMPLETE chosen subset of liberated vertices, t=|A|.
For t<=k the old pool cap suffices. Otherwise find t-k pairwise
compatible points in P\H, all compatible with every H vertex.
Then any H-clique extends by t-k in P, giving the required upper cap.
Any failed or capped test leaves the deletion UNKNOWN, so never prunes.
"""
import sys,json
from pathlib import Path
from global_partial_core_rank_shrink import groups,elems,has,A,I
def screen(P,L,k,budget=2000):
 nodes=cert=0
 def go(L,H,t):
  nonlocal nodes,cert
  if t>=k+1:
   nodes+=1
   if nodes>budget:return False
   Z=P&~H
   for z in elems(H):
    Z&=A[z]
    if Z.bit_count()<t-k:return False
   if not has(Z,t-k):return False
   cert+=1
  if t+L.bit_count()<k+1:return True
  for a in elems(L):
   L^=1<<a
   if not go(L&A[a],H&A[a],t+1):return False
  return True
 return go(L,P,0),nodes,cert
def scan(S,maxk=3):
 M=groups(S);P=M.get(0,0);n=len(S);tested=nodes=cert=0
 for k in range(1,maxk+1):
  for T in I.combinations(range(n),k):
   b=sum(1<<i for i in T);u=b;L=0
   while u:L|=M.get(u,0);u=(u-1)&b
   tested+=1
   if not has(L,k+1):return [S[i] for i in T],L.bit_count(),tested,nodes,cert
   ok,nv,cv=screen(P,L,k);nodes+=nv;cert+=cv
   if ok:return [S[i] for i in T],L.bit_count(),tested,nodes,cert
 return [],0,tested,nodes,cert
R=json.load(open(sys.argv[1]));out=[]
for j,r in enumerate(R):
 S=sorted(r['words']);old=len(S);steps=[]
 while True:
  T,L,tried,nodes,cert=scan(S)
  print(j,'size',len(S),'removed',T,'liberated',L,'tests',tried,'nodes',nodes,'rank checks',cert,flush=True)
  if not T:break
  B=[w for w in S if w not in T];steps.append(dict(removed=T,liberated=L,tests=tried,nodes=nodes,rank_checks=cert));S=B
 out.append(dict(core=j,initial=old,size=len(S),words=S,steps=steps))
 Path(sys.argv[2]).write_text(json.dumps(out))
