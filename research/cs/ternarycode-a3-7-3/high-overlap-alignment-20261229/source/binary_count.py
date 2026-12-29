"""Small exact binary adders and constant comparisons for CNF cardinality."""
from itertools import product
def xor2(C,a,b):
 z=C.var()
 C.add(a,b,-z);C.add(-a,-b,-z);C.add(-a,b,z);C.add(a,-b,z)
 return z
def and2(C,a,b):
 z=C.var();C.add(-z,a);C.add(-z,b);C.add(z,-a,-b);return z
def full(C,a,b,c):
 s=xor2(C,xor2(C,a,b),c);z=C.var()
 C.add(-a,-b,z);C.add(-a,-c,z);C.add(-b,-c,z);C.add(a,b,-z);C.add(a,c,-z);C.add(b,c,-z);return s,z
def binsum(C,xs):
 # carry-save compression by bit significance; finish with a ripple through two remaining rows.
 B=[list(xs)];i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  rr=list(row)+([carry] if carry is not None else [])
  if len(rr)==3:s,carry=full(C,*rr)
  elif len(rr)==2:s=xor2(C,*rr);carry=and2(C,*rr)
  elif len(rr)==1:s=rr[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
def exact(C,bits,k):
 assert k>=0 and k<(1<<len(bits))
 for i,v in enumerate(bits):C.add(v if k>>i&1 else -v)
def le(C,bits,k):
 if k>=(1<<len(bits))-1:return
 for i,v in enumerate(bits):
  if k>>i&1:continue
  C.add(*[(-bits[j] if k>>j&1 else bits[j]) for j in range(i+1,len(bits))],-v)
def ge(C,bits,k):
 if k<=0:return
 assert k<(1<<len(bits))
 for i,v in enumerate(bits):
  if not k>>i&1:continue
  C.add(*[(-bits[j] if k>>j&1 else bits[j]) for j in range(i+1,len(bits))],v)
