"""Exact two-word boundary-sign consistency. Local feasible groups must agree on common pair's sign signature."""
import json,sys,itertools,time
from functools import lru_cache
import numpy as np
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];R={x:k for k,x,sg in slots}
P=[tuple(p) for p,u,s,t in cats];S=[u for p,u,s,t in cats]
def dist(a,b):return sum(x!=y for x,y in zip(a,b))
def fixed(a,b):return dist(P[a],P[b])+(S[a]^S[b]).bit_count()
def interaction(a,b):return fixed(a,b)<3 and S[a]&S[b]!=0
@lru_cache(None)
def signs(c):
 u=S[c];out=[]
 for z in range(16):
  if z&u!=z:continue
  out.append(tuple(P[c])+tuple(1+(z>>i&1) if u>>i&1 else 0 for i in range(4)))
 return out
@lru_cache(None)
def boundary(a,b):
 inter=S[a]&S[b];d=fixed(a,b)
 return [z for z in range(16) if z&inter==z and d+z.bit_count()>=3]
@lru_cache(None)
def anchor_words(a,b,z):
 # Normalize first word all +, and second's signs outside overlap all +.
 return (tuple(P[a])+tuple(1 if S[a]>>i&1 else 0 for i in range(4)),
         tuple(P[b])+tuple(1+(z>>i&1) if S[b]>>i&1 else 0 for i in range(4)))
@lru_cache(None)
def sig1(a,b,c):
 out=0
 for z in boundary(a,b):
  A,B=anchor_words(a,b,z)
  if any(dist(w,A)>=3 and dist(w,B)>=3 for w in signs(c)):out|=1<<z
 return out
@lru_cache(None)
def sig2(a,b,c,d):
 out=0;m=sig1(a,b,c)&sig1(a,b,d)
 for z in boundary(a,b):
  if not m>>z&1:continue
  A,B=anchor_words(a,b,z);C=[w for w in signs(c) if dist(w,A)>=3 and dist(w,B)>=3];D=[w for w in signs(d) if dist(w,A)>=3 and dist(w,B)>=3]
  if any(dist(x,y)>=3 for x in C for y in D):out|=1<<z
 return out
def minimal_core(a,b,conditions,base):
 # Conditions: (mask, tuple witness slots). Greedily delete redundant conditions.
 L=conditions[:]
 for i in range(len(L)-1,-1,-1):
  m=base
  for j,(z,q) in enumerate(L):
   if j!=i:m&=z
  if not m:L.pop(i)
 return sorted({a,b}|{x for m,q in L for x in q})
def proof(sel,four=False):
 sel=list(sel);G={x:{y for y in sel if y!=x and interaction(R[x],R[y])} for x in sel}
 for a,b in itertools.combinations(sel,2):
  A,B=R[a],R[b]
  if S[A]&S[B]==0:continue
  base=sum(1<<z for z in boundary(A,B));mask=base;cond=[]
  if not base:return [a,b]
  for w in G[a]&G[b]:
   s=sig1(A,B,R[w])
   if s!=base:cond.append((s,(w,)));mask&=s
   if not mask:return minimal_core(a,b,cond,base)
  if not four:continue
  # Two further words that interact with one another and attach to both ends.
  nb=G[a]|G[b]
  for c in nb:
   for d in G[c]&nb:
    if d<=c or c in (a,b) or d in (a,b):continue
    if not ((c in G[a] or d in G[a]) and (c in G[b] or d in G[b])):continue
    s=sig2(A,B,R[c],R[d])
    if s!=base:cond.append((s,(c,d)));mask&=s
    if not mask:return minimal_core(a,b,cond,base)
 return None
if __name__=='__main__':
 seed=json.load(open('/tmp/a373-two-center-more-board.seedgroups.json'))[0];B=set(seed['base']);samples=json.load(open('/tmp/a373-atlas2-sample.json'))
 for four in [False,True]:
  cnt=0
  for i,e in enumerate(samples):
   sel=sorted(B-set(e['remove'])|set(e['add']));t=time.monotonic();core=proof(sel,four)
   if core:cnt+=1
   print('four',four,'sample',i,'core',len(core) if core else None,'seconds',round(time.monotonic()-t,3),flush=True)
  print('detected',cnt,'of',len(samples),'four',four,flush=True)
