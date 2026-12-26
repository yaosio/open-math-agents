"""Exact all-length NFA overlap for insertion square with both prefixes.
Canonical source x=(1,1^m,0,0^n,1,T), m,n>=0, T contains >=2 ones.
Include final exits and residual direct-star languages (<=2 ones after first0).
"""
from marker_language_overlap import collide
from itertools import product
from functools import lru_cache
class Lang:
 def __init__(self,name,stages):
  self.kind=name;self.k=6;self.full=0;self.beta_bit=1;self.start=0;self.move=[]
  for loops,mark in stages:
   i=len(self.move);D={a:[i]for a in loops}
   if mark is not None:D.setdefault(mark,[]).append(i+1)
   self.move.append(D)
  self.accept=len(self.move)-1
class P:
 def __init__(self,A,B,q):
  self.full=0;self.loops={};self.edges={}
  for i,j in product(range(len(A.move)),range(len(B.move))):
   L=False;E=set()
   for a,U in A.move[i].items():
    for u,v in product(U,B.move[j].get((a+q)%6,[])):
     if (u,v)==(i,j):L=True
     else:E.add((u,v))
   self.loops[i,j]=L;self.edges[i,j]=E
 @lru_cache(None)
 def paths(self,i,j):
  R={(i,j,0,self.loops[i,j])}
  for p,r in self.edges[i,j]:
   for u,v,_,_ in self.paths(p,r):R.add((u,v,0,True))
  return frozenset(R)
def fixed(*x):return [((),a)for a in x]
def T(prefix,edited=False,end=None):
 if end is None:
  st=fixed(prefix[0])+[((1,),prefix[1]),((0,),prefix[2])]
 else:st=fixed(prefix[0])+[((0,),prefix[1])]
 st+=[((0,),4 if edited else 1),((0,),1)]
 return st+[((0,1),None)]if end is None else st+[((0,1),end),((2,),None)]
A=[Lang('O'+str(s),fixed(s)+[((1,),0),((0,1),None)])for s in (1,2,3)]
for name,p in [('X',(1,0,1)),('Y',(3,0,1)),('W00',(2,0,1)),('W01',(2,0,5)),('W10',(2,4,1)),('W11',(2,4,5)),('V',(3,5)),('V1',(3,5)),('V2',(2,5)),('U',(2,5))]:
 A.append(Lang(name,T(p,name in ('V1','V2','U'),0 if name=='U'else 3 if name.startswith('V')else None)))
bad=[];checks=0
for a,b in product(A,repeat=2):
 if a.kind.startswith('O')and b.kind.startswith('O'):continue
 if a.kind in ['X','Y','W00']and b.kind.startswith('O') or b.kind in ['X','Y','W00']and a.kind.startswith('O'):continue
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if not cut and q==0 and a is b:continue
   checks+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('All-length NFA overlap checks',checks,'bad',len(bad),bad[:40])

# Exact residual direct-star languages, with small-length exclusions handled
# conservatively (T contains both symbols and N>=5 in the actual theorem).
D=[]
def runs(k,g):
 # S with exactly k ones and at least one zero in zero-run g.
 st=[]
 for z in range(k+1):
  if z==g:st+=fixed(0)
  st+=[((0,),1 if z<k else None)]
 return st
for mode in (0,1):
 # mode=0 remaining initial ones empty (source m=1), require >=1 one after first0.
 # mode=1 remaining initial ones positive (m>=2).
 for k in range(1-mode,3):
  for g in range(k+1):
   st=fixed(2,4)+ (fixed(1)+[((1,),0)] if mode else fixed(0)) + runs(k,g)
   D.append(Lang('D3a'+str((mode,k,g)),st))
# Sole zero with >=2 preceding1, and <=2 ones after first0.
for k in range(3):D.append(Lang('D3b'+str(k),fixed(2,1)+[((1,),4),((),0)]+fixed(*([1]*k))+[((),None)]))
# Starts1 with only that one, penultimate-zero donor.
D.append(Lang('D4a',fixed(2,1,0)+[((0,),4),((),0),((),None)]))
# Starts0 with at most2 ones; all remaining zeros after marker except one
# absent because marker was penultimate zero.
for k in (1,2):
 for l in range(k+1):
  for r in range(k-l+1):
   t=k-l-r
   st=fixed(2,0)+[((0,),1)]*l+[((0,),4)]
   st+=fixed(*([1]*r+[0]+[1]*t))+[((),None)]
   D.append(Lang('D4b'+str((l,r,t)),st))
   if l==0 and k==2:D.append(Lang('D4b_empty'+str((r,t)),fixed(2,4,*([1]*r+[0]+[1]*t))+[((),None)]))
extra=[];ncheck=0
for a,b in product([x for x in A if not x.kind.startswith('O') and x.kind not in ('X','Y','W00')],D):
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   ncheck+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):extra.append((a.kind,b.kind,q,cut))
print('Residual direct-star cross checks',ncheck,'bad',len(extra),extra[:80])

# Complementary restricted two-zero skeleton: first0+second0 immediately
# after leading1 run, then p zeros, one1, r zeros, p>=0,r>=1, excluding
# p=0,r=1 which overlaps prior free-star V1. Two disjoint subfamilies:
# p>=1,r>=1 or p=0,r>=2.
B=[]
for mode in range(2):
 def extend(st,end=False):
  st+=fixed(0)+[((0,),1)]if mode==0 else fixed(1)
  st+=fixed(*([0]if mode==0 else[0,0]))
  return st+[((0,),3),((2,),None)]if end else st+[((0,),None)]
 for name,h,c,d in [('Xb',1,0,0),('Yb',3,0,0),('B00',2,0,0),('B01',2,0,5),('B10',2,3,0),('B11',2,3,5)]:
  B.append(Lang(name+str(mode),extend(fixed(h)+[((1,),c),((),d)])))
 for name,h in [('BV',5),('BU',2)]:B.append(Lang(name+str(mode),extend(fixed(4,h),True)))
bad2=[];checks2=0
for a,b in product(B,A+B):
 if a.kind[:2] in ('Xb','Yb') or a.kind[:3]=='B00':
  if b.kind.startswith('O'):continue
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if not cut and q==0 and a is b:continue
   checks2+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad2.append((a.kind,b.kind,q,cut))
print('Restricted complementary two-zero family checks',checks2,'bad',len(bad2),bad2[:100])
