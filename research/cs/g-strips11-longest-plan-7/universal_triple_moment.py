"""Exact joint probabilities of strong triple and universal triple via one
outside variable. Condition only on shared effect row projections, keeping
independent private ternary choices as grouped conditional counts."""
from fractions import Fraction
from pathlib import Path
from itertools import combinations
from functools import lru_cache
import numpy as np,re,time
F=730;n=7
T={}
for typ,path in [(0,'strong-triple-table.txt'),(1,'strong-four-conditional-table.txt')]:
 z,c1,c2=Path(path).read_text().splitlines();T[typ,1]=np.array(list(map(int,c1.split())),dtype=np.int64);T[typ,2]=np.array(list(map(int,c2.split())),dtype=np.int64)
p={0:Fraction(int(Path('strong-triple-table.txt').read_text().splitlines()[0]),F**6),1:Fraction(int(Path('strong-four-conditional-table.txt').read_text().splitlines()[0]),F**6)}
j=Fraction(int(re.search(r'intersection count (\d+)',Path('strong-four-slice-joint.log').read_text())[1]),F**6)
@lru_cache(None)
def grouped(typ,maps):
 h=len(maps);rad=10 if typ==0 else 28;positions=2+typ;nrows=2*h;table=T[typ,h];idx=np.arange(len(table),dtype=np.int64);key=np.zeros(len(table),dtype=np.int64);mul=1
 for mp in maps:
  b=3**len(mp)+1;lut=np.array([sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=rad-1 else b-1 for z in range(rad)],dtype=np.int64)
  for _ in range(2):
   key+=mul*lut[idx%rad];idx//=rad;mul*=b
 v=np.zeros(mul,dtype=np.int64);np.add.at(v,key,table);return v
def local_vs(E,C,v):
 triple,pivot=E;order=list(C)+[z for z in triple if z not in C];return [z for z in order if z!=v]+([] if pivot is None else [pivot])
@lru_cache(None)
def mixed(t1,t2,m1,m2,unions):
 A=grouped(t1,m1);B=grouped(t2,m2);assert len(A)==len(B);h=len(m1);acc=0
 sizes=[3**len(m)+1 for m in m1]
 for i,(a,b)in enumerate(zip(A,B)):
  if not a or not b:continue
  w=1;q=i
  for s,u in zip(sizes,unions):
   for _ in range(2):
    if q%s!=s-1:w*=3**(6-u)
    q//=s
  acc+=int(a)*int(b)*w
 return Fraction(acc,F**(12-2*h))
def joint(A,B):
 a,pa=A;b,pb=B;t1=int(pa is not None);t2=int(pb is not None);C=sorted(set(a)&set(b));h=len(C)
 if h==0:return p[t1]*p[t2]
 if h==3:
  if not t1 or not t2:return p[0]
  if pa==pb:return p[1]
  return j
 m1=[];m2=[];unions=[]
 for v in C:
  x=local_vs(A,C,v);y=local_vs(B,C,v);c=sorted(set(x)&set(y));m1.append(tuple(x.index(q)for q in c));m2.append(tuple(y.index(q)for q in c));unions.append(len(set(x)|set(y)))
 return mixed(t1,t2,tuple(m1),tuple(m2),tuple(unions))
tr=list(combinations(range(n),3));A=[(x,None)for x in tr];B=[(x,y)for x in tr for y in range(n)if y not in x]
t=time.monotonic();EA=len(A)*p[0];EB=len(B)*p[1];AA=EA+2*sum(joint(x,y)for x,y in combinations(A,2));BB=EB+2*sum(joint(x,y)for x,y in combinations(B,2));AB=sum(joint(x,y)for x in A for y in B)
# Independent earlier analytic induced triple second moment.
p1=Fraction(290823351150506656788130133,8595251659407115298000000000);p2=Fraction(169029697718122502611,3225840367576324000000)
assert AA==EA+2*(70*p[0]**2+315*p1+210*p2)
print('EA',float(EA),'EB',float(EB),'AA',float(AA),'BB',float(BB),'AB',float(AB),'seconds',time.monotonic()-t,flush=True)
print('only uniform outsider event second moment',float(EB**2/BB))
best=(EA**2/AA,Fraction(0))
for den in (1,10,100,1000):
 for k in range(0,1001):
  l=Fraction(k,den);q=(EA+l*EB)**2/(AA+2*l*AB+l*l*BB)
  if q>best[0]:best=q,l
print('best combined exact lower',float(best[0]),best[0],'B weight',best[1],flush=True)
