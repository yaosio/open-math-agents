"""A piecewise-affine extension of the 16-component parity lift.
Split designated components on one b bit; each subcube has an independent
affine map to the two hidden columns. A cross-block bad-distance condition
is an affine linear span, represented by a separating dual character.
"""
import itertools,sys,time
from pathlib import Path
from pysat.solvers import Solver
A=[a for a in range(32)if a.bit_count()%2==0]
split=int(sys.argv[1]);mode=sys.argv[2];bud=int(sys.argv[3])
B=[]
for a in A:
 if mode=='all' or mode=='near' and a in (0,3) or mode=='one' and a==3:
  for z in (0,1):B.append((a,{split:z},[j for j in range(5)if j!=split]))
 else:B.append((a,{},list(range(5))))
class CNF:
 def __init__(self):self.v=0;self.E=[]
 def new(self):self.v+=1;return self.v
 def add(self,*a):self.E.append(list(a))
 def xor(self,a,b,z):
  self.add(-a,-b,-z);self.add(a,b,-z);self.add(a,-b,z);self.add(-a,b,z)
 def parity(self,V):
  a=V[0]
  for b in V[1:]:
   t=self.new();self.xor(a,b,t);a=t
  return a
for T in [5,1]:
 start=time.monotonic();f=CNF();P={}
 for a,(v,fix,free) in enumerate(B):
  for q in free+[5]:
   for j in range(4):P[a,q,1<<j]=f.new()
   for h in range(1,16):
    if h.bit_count()==1:continue
    z=h&-h;P[a,q,h]=f.new();f.xor(P[a,q,z],P[a,q,h^z],P[a,q,h])
   if q<5:f.add(P[a,q,1],P[a,q,2]);f.add(P[a,q,4],P[a,q,8])
  for i,j in itertools.combinations(free,2):
   dg=[]
   for h in(1,2,4,8):
    v=f.new();f.xor(P[a,i,h],P[a,j,h],v);dg.append(v)
   f.add(*dg)
 def separation(i,j,S,chars):
  a,fi,ri=B[i];b,fj,rj=B[j]
  # Fixed unequal bits outside the allowed coordinate differ-set exclude all pairs.
  if any(k not in S and k in fi and k in fj and fi[k]!=fj[k] for k in range(5)):return
  W=[]
  for h in chars:
   z=f.new();W.append(z);const=[P[i,5,h],P[j,5,h]]
   for k in range(5):
    if k in S:
     if k in ri:f.add(-z,-P[i,k,h])
     if k in rj:f.add(-z,-P[j,k,h])
    elif k in ri and k in rj:
     x,y=P[i,k,h],P[j,k,h];f.add(-z,-x,y);f.add(-z,x,-y)
    elif k in ri and fj[k]:const.append(P[i,k,h])
    elif k in rj and fi[k]:const.append(P[j,k,h])
   p=f.parity(const);f.add(-z,p)
  f.add(*W)
 for i,(a,fi,ri)in enumerate(B):
  for j,(b,fj,rj)in enumerate(B[:i]):
   q=a^b
   if q.bit_count()>2:continue
   if q.bit_count()==2:
    separation(i,j,{k for k in range(5)if q>>k&1},range(1,16))
   elif q==0:
    # Same component, opposite split bits; distance1 and distance2 supports.
    separation(i,j,{split},range(1,4));separation(i,j,{split},(4,8,12))
    for k in range(5):
     if k!=split:separation(i,j,{split,k},range(1,16))
 # new vertices constraints
 for u,t in [(1,0),(2,T)]:
  for i,(a,fix,free)in enumerate(B):
   q=a^u
   if q.bit_count()!=1:continue
   for b in range(32):
    if a==0 and b==0 or any((b>>j&1)!=v for j,v in fix.items()):continue
    r=(q|b).bit_count()
    if r>2:continue
    z=[]
    for j in range(4):
     x=f.parity([P[i,5,1<<j]]+[P[i,k,1<<j]for k in free if b>>k&1]);z.append(-x if t>>j&1 else x)
    if r==1:f.add(*z[:2]);f.add(*z[2:])
    else:f.add(*z)
 print('split',split,mode,'blocks',len(B),'new label',T,'vars',f.v,'clauses',len(f.E),'build',time.monotonic()-start,flush=True)
 with Solver(name='cadical195',bootstrap_with=f.E)as s:
  for bd in [min(bud,10000),bud]:
   s.conf_budget(bd);r=s.solve_limited(expect_interrupt=True)
   print('budget',bd,'SAT',r,'time',time.monotonic()-start,flush=True)
   if r:
    z=set(s.get_model());C=[]
    def val(i,k):return sum(h for h in(1,2,4,8)if P[i,k,h]in z)
    for i,(a,fix,free)in enumerate(B):
     for b in range(32):
      if (a==0 and b==0)or any((b>>j&1)!=v for j,v in fix.items()):continue
      v=val(i,5)
      for j in free:
       if b>>j&1:v^=val(i,j)
      C.append(''.join(str((a>>j&1)+2*(b>>j&1))for j in range(5))+str(v&3)+str(v>>2))
    C.extend(['1000000','01000'+str(T&3)+str(T>>2)])
    assert len(C)==513 and len(set(C))==513 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in itertools.combinations(C,2))
    Path('answer-7-3-affine-subcube.txt').write_text('\n'.join(C)+'\n');print('FOUND',len(C));sys.exit()
   if r is False:break
