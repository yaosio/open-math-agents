"""Independent p-adic cylinder domain representation.
No bitsets: forbidden cylinders are disjoint or nested, so exact coverage
is integer addition at the deepest represented prime-power modulus."""
def constrain(dom,p,m,r,equal):
 r%=m
 m0,r0,forb=dom.get(p,(1,0,()))
 if equal:
  if (r-r0)%min(m,m0):return False
  if m>m0:m0,r0=m,r
  new=[]
  for f,x in forb:
   if (x-r0)%min(f,m0):continue
   if f<=m0:return False
   new.append((f,x))
 else:
  if (r-r0)%min(m,m0):return True
  if m<=m0:return False
  new=[]
  for f,x in forb:
   if (x-r)%min(f,m):
    new.append((f,x))
   elif f<=m:return True # new restriction already implied
   # else remove old covered cylinder
  new.append((m,r))
 if new:
  L=max(f for f,x in new)
  if sum(L//f for f,x in new)>=L//m0:return False
 dom[p]=(m0,r0,tuple(new));return True

def test_random():
 from symbolic_shadow import constrain as bitset
 import random
 rng=random.Random(91);cnt=0
 for p in [2,3,5,7,11]:
  for _ in range(1000):
   a={};b={}
   for j in range(20):
    m=p**rng.randrange(0,7);r=rng.randrange(m);eq=bool(rng.getrandbits(1))
    x=constrain(a,p,m,r,eq);y=bitset(b,p,m,r,eq);assert x==y,(p,m,r,eq,a,b,x,y)
    cnt+=1
    if not x:break
 print('Random CRT domains independently agree',cnt,flush=True)
if __name__=='__main__':
 import sys,time
 import symbolic_shadow as s
 test_random()
 s.constrain=constrain
 q=int(sys.argv[1]);lo=int(sys.argv[2]) if len(sys.argv)>2 else 4;hi=int(sys.argv[3]) if len(sys.argv)>3 else 125;cap=int(sys.argv[4]) if len(sys.argv)>4 else 200
 nall=0;long=0;unc=0;t=time.monotonic()
 for R in range(lo,hi+1):
  n,l,c=s.test(R,q,cap,reuse=False);nall+=n;long=max(long,l);unc+=bool(c)
  print('Q',q,'R',R,'nodes',n,'maxlen',l,'unresolved',c,flush=True)
 print('TOTAL TREE',q,'nodes',nall,'maxlen',long,'unresolved R',unc,'seconds',time.monotonic()-t,flush=True)
