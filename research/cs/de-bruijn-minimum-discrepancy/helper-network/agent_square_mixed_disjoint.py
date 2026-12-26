"""Exact mixed-donor extension of the twisted-phase DFA audit."""
from agent_square_orbit_automata import DFA
from collections import deque
from itertools import product
import json
class Mixed(DFA):
 def __init__(self,k,d,e,kind,cap2=None):
  a=k-5;A=a+2;C=a+3;D=a+4;ordinary=set(range(1,a+1))
  self.k=k;self.kind='M'+kind;self.start=('prefix',0)
  if kind=='X':prefix=(a,0);x=d;y=e;end=None
  elif kind=='Y':prefix=(A,0);x=d;y=e;end=None
  elif kind[0]=='W':prefix=(a+1,0);x=C if kind[1]=='1'else d;y=0 if kind[2]=='1'else e;end=None
  elif kind in ('V','V1','U'):prefix=(A if kind=='V'else a+1,);x=C;y=0;end=D if kind=='U'else A
  else:raise ValueError(kind)
  bits={v:1<<(v-1)for v in ordinary};full=sum(bits.values())
  def next_(s,h):
   if s[0]=='prefix':
    i=s[1]
    if h!=prefix[i]:return None
    return ('prefix',i+1)if i+1<len(prefix)else ('body',0,0,0)
   if s[0]=='end':return None
   _,j,mask,c=s
   if j<2:
    if h==(x if j==0 else y):
     if j==0 and c<1:return None
     return ('body',j+1,mask,c)
    allowed=ordinary-{d,e}if j==0 else ordinary-{e,2}
    if h in allowed:
     c+=int(h==2) if cap2 is not None else 0
     if cap2 is not None and c>cap2:return None
     return ('body',j,mask|bits[h],c)
    return None
   if h in ordinary-{2}:
    c+=int(h==2)if cap2 is not None else 0
    if cap2 is not None and c>cap2:return None
    return ('body',2,mask|bits[h],c)
   if h==end and mask==full:return ('end',)
   return None
  self.move={};Q=deque([self.start]);seen={self.start}
  while Q:
   s=Q.popleft();D0={}
   for h in range(k):
    t=next_(s,h)
    if t is None:continue
    D0[h]=t
    if t not in seen:seen.add(t);Q.append(t)
   self.move[s]=D0
  self.states=tuple(self.move);self.accept={s for s in self.states if s==('end',)or (end is None and s[0]=='body'and s[1]==2 and s[2]==full)}
def run(cap2=None):
 k=8;names=('X','Y','W00','W01','W10','W11','V','V1','U')
 A=[DFA(k,2,z)for z in names]+[Mixed(k,3,1,z,cap2)for z in names];bad=[]
 print('states',[(a.kind,len(a.states))for a in A],flush=True)
 for a,b in product(A,repeat=2):
  if a.kind[0]!='M'and b.kind[0]!='M':continue
  for q in range(k):
   for cut in (False,True):
    if not cut and q==0 and a==b:continue
    W=a.collision(b,q,cut)
    if W:
     w,j=W;v=tuple((x+q)%k for x in w[j:])+tuple((x+q+1)%k for x in w[:j])
     bad.append((a.kind,b.kind,q,j,w,v))
 print('cap2',cap2,'nontrivial phase collisions',len(bad),bad[:3],flush=True)
 json.dump(bad,open(f'agent-square-mixed-order-restricted-collisions-cap{cap2}.json','w'))
if __name__=='__main__':run(2)
