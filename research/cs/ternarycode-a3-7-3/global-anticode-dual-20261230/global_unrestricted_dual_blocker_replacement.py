"""Exact small replacement compression of global conditional-dual blockers.
Every deficient vertex must be adjacent (distance1/2) to some selected
word. Retain a compatible base B from a certified mask, remove k<=3
members. Cover remaining deficit U by one/two mutually compatible
replacement words, also compatible with B. A smaller mask is globally
valid with the same dual. Iterate strictly decreasing size; enumerate
same-size alternatives via one/two replacements afterwards.
"""
import sys,json,itertools as I
from pathlib import Path
from global_unrestricted_anticode_conditional_dual import W,K,ALL,bits,blocked
N=len(W);A=[ALL^(k|(1<<i)) for i,k in enumerate(K)]
def pool(B):
 Q=ALL
 for w in B:Q&=A[w]
 return Q
def allcover(P,U):
 for y in bits(U):
  P&=K[y]
  if not P:break
 return P
def replacements(B,U,t):
 P=pool(B)
 if not U:yield ();return
 if t==1:
  for x in bits(allcover(P,U)):yield (x,)
 elif t==2:
  y=(U&-U).bit_length()-1
  for x in bits(P&K[y]):
   Rem=U&~K[x]
   if not Rem:continue
   for z in bits(allcover(P&A[x],Rem)):yield tuple(sorted((x,z)))
def minimize(S,D):
 T=list(S)
 for w in list(T):
  B=[v for v in T if v!=w]
  if not(D&~blocked(B)):T=B
 return sorted(T)
def shrink(S,D):
 T=list(S)
 for k in (2,3):
  for R in I.combinations(T,k):
   B=[v for v in T if v not in R];U=D&~blocked(B)
   for t in range(1,k):
    q=next(replacements(B,U,t),None)
    if q is not None:
     C=minimize(B+list(q),D)
     assert len(C)<len(S) and not(D&~blocked(C))
     return C,list(R),list(q)
 return None
F=json.load(open(sys.argv[1]));out=[];masks={}
for j,r in enumerate(F):
 D=sum(1<<i for i in r['deficient']);S=sorted(r['words']);old=len(S);steps=[]
 while True:
  q=shrink(S,D)
  if q is None:break
  S,R,T=q;steps.append(dict(removed=R,replaced=T,size=len(S)));print(j,'shrank',len(S),'remove',R,'add',T,flush=True)
 orig=tuple(S);local={orig}
 for k in (1,2):
  for R in I.combinations(S,k):
   B=[v for v in S if v not in R];U=D&~blocked(B)
   for T in replacements(B,U,k):
    C=tuple(minimize(B+list(T),D));local.add(C)
    if len(local)>500:break
   if len(local)>500:break
  if len(local)>500:break
 for q in local:masks.setdefault(q,j)
 print(j,'initial',old,'final',len(S),'alternatives',len(local),'min',min(map(len,local)),flush=True)
 out.append(dict(dual=j,initial=old,words=S,steps=steps,alternatives=len(local)))
Path(sys.argv[2]).write_text(json.dumps(dict(masks=[dict(words=q,dual=j) for q,j in masks.items()],results=out)))
print('END',len(masks),'min',min(map(len,masks)),flush=True)
