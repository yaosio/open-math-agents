from pysat.solvers import Solver
class CNF:
 def __init__(self,n):self.v=n;self.E=[];self.zero=self.new();self.E.append([-self.zero])
 def new(self):self.v+=1;return self.v
 def add(self,*a):self.E.append(list(a))
 def xx(self,a,b):
  if a==self.zero:return b
  if b==self.zero:return a
  z=self.new();self.add(-a,-b,-z);self.add(a,b,-z);self.add(a,-b,z);self.add(-a,b,z);return z
 def AND(self,a,b):
  if a==self.zero or b==self.zero:return self.zero
  z=self.new();self.add(-z,a);self.add(-z,b);self.add(-a,-b,z);return z
 def OR(self,a,b):return -self.AND(-a,-b)
 def maj(self,a,b,c):
  if c==self.zero:return self.AND(a,b)
  z=self.new();self.add(-a,-b,z);self.add(-a,-c,z);self.add(-b,-c,z);self.add(a,b,-z);self.add(a,c,-z);self.add(b,c,-z);return z
 def sum2(self,a,b):
  c=self.zero;S=[]
  for i in range(max(len(a),len(b))):
   p=a[i]if i<len(a)else self.zero;q=b[i]if i<len(b)else self.zero
   S.append(self.xx(self.xx(p,q),c));c=self.maj(p,q,c)
  S.append(c);return S
 def count(self,V):
  if not V:return [self.zero]
  Q=[[x]for x in V]
  while len(Q)>1:
   Q=[self.sum2(Q[i],Q[i+1])if i+1<len(Q)else Q[i]for i in range(0,len(Q),2)]
  return Q[0]
 def gt(self,A,B):
  eq=-self.zero;gt=self.zero
  for i in reversed(range(max(len(A),len(B)))):
   a=A[i]if i<len(A)else self.zero;b=B[i]if i<len(B)else self.zero
   gt=self.OR(gt,self.AND(eq,self.AND(a,-b)));eq=self.AND(eq,-self.xx(a,b))
  return gt

count=0
for a in range(1,6):
 for b in range(1,6):
  f=CNF(a+b);v=f.gt(f.count(list(range(1,a+1))),f.count(list(range(a+1,a+b+1))));f.add(v)
  with Solver(name='cadical195',bootstrap_with=f.E)as S:
   for m in range(1<<(a+b)):
    l=[i+1 if m>>i&1 else -i-1 for i in range(a+b)]
    assert S.solve(assumptions=l)==((m&((1<<a)-1)).bit_count()>(m>>a).bit_count())
    count+=1
print('binary gain comparator exhaustive assignments',count)
