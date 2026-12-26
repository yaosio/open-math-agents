"""Exact all-length twisted-orbit disjointness via finite product automata.

For regular word families L,M, a twisted phase equality is x=P S in L,
y=translate_q(S) translate_(q+1)(P) in M. Guess the two intermediate
automaton states. Reachability of prefix and suffix in synchronized DFA
products is independent. No bound or enumeration of word lengths.
"""
from collections import deque
from functools import lru_cache
from itertools import product
import sys,json
class DFA:
 def __init__(self,k,beta,kind):
  a=k-5;A=a+2;C=a+3;D=a+4;ordinary=set(range(1,a+1));other=ordinary-{beta}
  self.k=k;self.kind=kind;self.start=('prefix',0)
  if kind=='X':prefix=(a,0);x=y=beta;end=None
  elif kind=='Y':prefix=(A,0);x=y=beta;end=None
  elif kind[0]=='W':prefix=(a+1,0);x=C if kind[1]=='1'else beta;y=0 if kind[2]=='1'else beta;end=None
  elif kind in ('V','V1','U'):prefix=(A if kind=='V'else a+1,);x=C;y=0;end=D if kind=='U'else A
  else:raise ValueError(kind)
  bits={v:1<<i for i,v in enumerate(sorted(other))};full=sum(bits.values())
  def next_(s,h):
   if s[0]=='prefix':
    i=s[1]
    if h!=prefix[i]:return None
    return ('prefix',i+1)if i+1<len(prefix)else ('body',0,0,False)
   if s[0]=='end':return None
   _,j,mask,b=s
   if j<2:
    if h==(x if j==0 else y):return ('body',j+1,mask,False)
    if h in other:return ('body',j,mask|bits[h],False)
    return None
   if h in ordinary:return ('body',2,mask|bits.get(h,0),b or h==beta)
   if h==end and mask==full and b:return ('end',)
   return None
  self.move={};Q=deque([self.start]);seen={self.start}
  while Q:
   s=Q.popleft();D={}
   for h in range(k):
    t=next_(s,h)
    if t is None:continue
    D[h]=t
    if t not in seen:seen.add(t);Q.append(t)
   self.move[s]=D
  self.states=tuple(self.move);self.accept={s for s in self.states if s==('end',)or (end is None and s==('body',2,full,True))}
 @lru_cache(None)
 def reach(self,other,q,s,t,nonempty=True):
  # Return shortest representative for every reachable synchronized endpoint.
  # Empty word is excluded by initially traversing one legal edge.
  result={};Q=deque()
  if not nonempty:result[(s,t)]=();Q.append((s,t))
  else:
   for h,v in self.move[s].items():
    w=other.move[t].get((h+q)%self.k)
    if w is not None and (v,w) not in result:
     result[v,w]=(h,);Q.append((v,w))
  while Q:
   v,w=Q.popleft();p=result[v,w]
   for h,s in self.move[v].items():
    t=other.move[w].get((h+q)%self.k)
    if t is not None and (s,t) not in result:result[s,t]=p+(h,);Q.append((s,t))
  return result
 def collision(self,other,q,cut):
  if not cut:
   for (p,r),W in self.reach(other,q,self.start,other.start).items():
    if p in self.accept and r in other.accept:return W,0
   return None
  # Prefix P maps from (A.start,B.afterSuffix) to (A.afterPrefix,B.accept).
  P={}
  for r in other.states:
   for (p,t),W in self.reach(other,(q+1)%self.k,self.start,r).items():
    if t in other.accept:P.setdefault((p,r),W)
  # Suffix S maps from (A.afterPrefix,B.start) to (A.accept,B.afterSuffix).
  for p in self.states:
   for (s,r),W in self.reach(other,q,p,other.start).items():
    if s in self.accept and (p,r)in P:return P[p,r]+W,len(P[p,r])
  return None
def run(k,beta):
 A=[DFA(k,beta,z)for z in ('X','Y','W00','W01','W10','W11','V','V1','U')];bad=[]
 print(k,beta,'states',[(a.kind,len(a.states))for a in A],flush=True)
 for a,b in product(A,repeat=2):
  for q in range(k):
   for cut in (False,True):
    if not cut and q==0 and a==b:continue
    W=a.collision(b,q,cut)
    if W:
     w,j=W;v=tuple((x+q)%k for x in w[j:])+tuple((x+q+1)%k for x in w[:j])
     bad.append((a.kind,b.kind,q,j,w,v))
 print(k,beta,'nontrivial phase collisions',len(bad),bad[:2],flush=True)
 json.dump(bad,open(f'agent-square-orbit-collisions-{k}-{beta}.json','w'))
 return not bad
if __name__=='__main__':
 for k,beta in ((6,1),(7,1),(7,2),(8,2)):run(k,beta)
