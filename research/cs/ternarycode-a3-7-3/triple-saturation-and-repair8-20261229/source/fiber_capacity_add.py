"""Try exact shared decision diagram for all deletion masks; no enumeration of individual masks.
Leaves encode (count singleton+double enabled, count full enabled).
"""
from full_fiber_repair import prepare,F,TAIL,PREF
from itertools import combinations
from collections import Counter
from functools import lru_cache
import sys,time,math,json
def make_flags(blocks):
 out=[]
 for y in range(81):
  ids=[81*a+y for a in range(27)];P=[tuple(F[i,:3]) for i in ids]
  for k in (1,2,3):
   masks=set()
   for q in combinations(range(27),k):
    if all(sum(x!=z for x,z in zip(P[a],P[b]))==3 for a,b in combinations(q,2)):
     m=0
     for j in q:m|=blocks[ids[j]]
     masks.add(m)
   minimal=[]
   for m in sorted(masks,key=int.bit_count):
    if not any(a&m==a for a in minimal):minimal.append(m)
   out.append((k,tuple(sorted(minimal))))
 return out
class ADD:
 def __init__(self,order,cap):
  self.node=[(-1,0,0)];self.terminal={0:0};self.order=order;self.pos={j:i for i,j in enumerate(order)};self.cache={};self.cap=cap
 def term(self,z):
  if z not in self.terminal:self.terminal[z]=len(self.node);self.node.append((-1,z,z))
  return self.terminal[z]
 def mk(self,j,a,b):
  if a==b:return a
  q=(j,a,b)
  if q not in self.cache:
   if len(self.node)>=self.cap:raise RuntimeError('node cap')
   self.cache[q]=len(self.node);self.node.append(q)
  return self.cache[q]
 @lru_cache(None)
 def dnf(self,masks):
  if not masks:return 0
  if masks[0]==0:return self.term(1)
  v=min((self.pos[j] for j in range(33) if any(m>>j&1 for m in masks)),default=33)
  if v==33:return self.term(1)
  b=1<<self.order[v]
  a=tuple(m for m in masks if not m&b);q=tuple(sorted(set(m&~b for m in masks)))
  return self.mk(v,self.dnf(a),self.dnf(q))
 @lru_cache(maxsize=2000000)
 def plus(self,a,b):
  if a==0:return b
  if b==0:return a
  if a>b:return self.plus(b,a)
  va,al,ah=self.node[a];vb,bl,bh=self.node[b]
  if va<0 and vb<0:return self.term(al+bl)
  j=min(va if va>=0 else 33,vb if vb>=0 else 33)
  if va!=j:al=ah=a
  if vb!=j:bl=bh=b
  return self.mk(j,self.plus(al,bl),self.plus(ah,bh))
 @lru_cache(None)
 def scale(self,a,k):
  j,l,h=self.node[a]
  if j<0:return self.term(k*l)
  return self.mk(j,self.scale(l,k),self.scale(h,k))
 def total(self,roots,weights):
  Q=[self.scale(a,w) for a,w in zip(roots,weights)]
  while len(Q)>1:
   P=[]
   for i in range(0,len(Q)-1,2):P.append(self.plus(Q[i],Q[i+1]))
   if len(Q)%2:P.append(Q[-1])
   Q=P;print('remaining diagrams',len(Q),'nodes',len(self.node),flush=True)
  return Q[0]
 def count(self,a):
  @lru_cache(None)
  def dfs(a,level):
   j,l,h=self.node[a]
   if j<0:return {(k,l):math.comb(33-level,k) for k in range(34-level)}
   R=Counter()
   for child,offset in ((l,0),(h,1)):
    for (k,v),n in dfs(child,j+1).items():
     for t in range(j-level+1):R[k+t+offset,v]+=n*math.comb(j-level,t)
   return R
  return dfs(a,0)
if __name__=='__main__':
 cap=int(sys.argv[1]);start=time.monotonic()
 for name,cc,A,b,g in prepare():
  if 'orbseed-2' not in name:continue
  fl=make_flags(b);freq=Counter(j for k,Q in fl for m in Q for j in range(33) if m>>j&1);order=sorted(range(33),key=lambda j:-freq[j]);D=ADD(order,cap)
  try:
   roots=[D.dnf(Q) for k,Q in fl];print('individual BDD nodes',len(D.node),'sec',time.monotonic()-start,flush=True)
   q=D.total(roots,[82 if k<3 else 1 for k,_ in fl]);R=D.count(q);H=Counter()
   for (k,v),n in R.items():
    if k>=4 and v//82+min(k-4,v%82)>=3*k+1:H[k]+=n
   print('exact survivors all k',dict(H),'sec',time.monotonic()-start,flush=True);json.dump(dict(counts=H,nodes=len(D.node)),open('/tmp/a373-fiber-capacity-add.json','w'))
  except RuntimeError as e:print(str(e),'nodes',len(D.node),'seconds',time.monotonic()-start,flush=True)
