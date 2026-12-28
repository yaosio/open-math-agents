# Enumerate realizable one-point extension cells of a triangular order type.
# A new point's order type changes only when crossing a line through two old
# points. Each bounded cell has a line intersection vertex; sample its local
# sectors with exact rational arithmetic. Output chirotope signs only, with
# points sorted lexicographically (equivalently a generic tiny axis shear).
from fractions import Fraction as F
from math import gcd
from functools import cmp_to_key
from pathlib import Path
import struct,itertools,json,sys,time,os
p=Path(__file__).resolve().parent.parent
def orient(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def hull(P):
 A=sorted(P)
 def chain(A):
  z=[]
  for x in A:
   while len(z)>1 and orient(z[-2],z[-1],x)<=0:z.pop()
   z.append(x)
  return z[:-1]
 return chain(A)+chain(A[::-1])
def lines(P):
 L=set()
 for x,y in itertools.combinations(P,2):
  a=x[1]-y[1];b=y[0]-x[0];c=-(a*x[0]+b*x[1]);g=gcd(gcd(a,b),c);a//=g;b//=g;c//=g
  if a<0 or (a==0 and b<0):a,b,c=-a,-b,-c
  L.add((a,b,c))
 return sorted(L)
def val(L,x):return L[0]*x[0]+L[1]*x[1]+L[2]
def inside(H,x,strict):
 return all(orient(H[i],H[(i+1)%len(H)],x)>0 if strict else orient(H[i],H[(i+1)%len(H)],x)>=0 for i in range(len(H)))
def angular_cmp(u,v):
 def half(z):return (z[1]<0 or (z[1]==0 and z[0]<0))
 if half(u)!=half(v):return 1 if half(u) else -1
 z=u[0]*v[1]-u[1]*v[0]
 return -1 if z>0 else 1 if z<0 else 0
def signword(P):
 P=sorted(P);s=[]
 for a,b,c in itertools.combinations(P,3):
  z=orient(a,b,c);assert z
  s.append('1' if z>0 else '0')
 return ''.join(s)
def extension(P):
 H=hull(P);L=lines(P);verts=set()
 for (a,b,c),(d,e,f) in itertools.combinations(L,2):
  det=a*e-b*d
  if det:
   x=(F(b*f-c*e,det),F(c*d-a*f,det))
   if inside(H,x,False):verts.add(x)
 out={}
 for x in verts:
  V=[val(l,x) for l in L]
  rays=set()
  for (a,b,c),w in zip(L,V):
   if w:continue
   g=gcd(a,b);z=(b//g,-a//g);rays.add(z);rays.add((-z[0],-z[1]))
  D=sorted(rays,key=cmp_to_key(angular_cmp))
  assert len(D)>=4
  for i,v in enumerate(D):
   w=D[(i+1)%len(D)]
   d=(v[0]+w[0],v[1]+w[1]);assert d!=(0,0)
   eps=F(1)
   for (a,b,c),z in zip(L,V):
    r=a*d[0]+b*d[1]
    if z and r:eps=min(eps,abs(z)/(2*abs(r)))
   q=(x[0]+eps*d[0],x[1]+eps*d[1])
   if not inside(H,q,True):continue
   signs=tuple(val(l,q)>0 for l in L)
   if signs not in out:
    assert all(val(l,q) for l in L)
    out[signs]=q
 return list(out.values())
def base(i):
 b=(p/'prior-work/data/otypes3filter09.b16').read_bytes()[i*36:(i+1)*36]
 v=struct.unpack('<18H',b)
 return list(zip(v[::2],v[1::2]))
if __name__=='__main__':
 ids=list(map(int,sys.argv[1:])) or [0,52275,55192,55198,17549,35661,55195,55230]
 t=time.perf_counter();records=[];prefix=os.environ.get('EXT_PREFIX','extension')
 with open(p/(prefix+'_chirotopes.txt'),'w') as f:
  for i in ids:
   P=base(i);Q=extension(P);seen=set()
   for q in Q:
    s=signword(P+[q])
    if s in seen:continue
    seen.add(s);f.write(s+'\n')
    records.append({'base':i,'x':[q[0].numerator,q[0].denominator],'y':[q[1].numerator,q[1].denominator]})
   print(i,'cells',len(Q),'unique signwords',len(seen),'elapsed',time.perf_counter()-t,flush=True)
 (p/(prefix+'_records.json')).write_text(json.dumps(records));print('TOTAL',len(records))
