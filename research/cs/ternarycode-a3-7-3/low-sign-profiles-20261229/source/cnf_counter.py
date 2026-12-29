class CNF:
 def __init__(self,n):self.n=n;self.C=[];self.Y={};self.true=self.var();self.add(self.true)
 def var(self):self.n+=1;return self.n
 def add(self,*c):self.C.append(c)
 def count(self,xs,j):
  # recurrence y(i,j) iff >=j successes among first i variables; repeated literals permitted
  xs=tuple(xs);key=(xs,j)
  if j<=0:return self.true
  if j>len(xs):return -self.true
  if key in self.Y:return self.Y[key]
  a=self.count(xs[:-1],j);b=self.count(xs[:-1],j-1);x=xs[-1];y=self.var();self.Y[key]=y
  self.add(-a,y);self.add(-b,-x,y);self.add(-y,a,b);self.add(-y,a,x);return y
 def exact(self,xs,k):self.add(self.count(xs,k));self.add(-self.count(xs,k+1))
 def atmost(self,xs,k):self.add(-self.count(xs,k+1))
 def dump(self,p):
  with open(p,'w') as f:f.write(f'p cnf {self.n} {len(self.C)}\n');f.writelines(' '.join(map(str,c))+' 0\n' for c in self.C)

 def merge_unary(self,a,b,k):
  if not a:return b[:k]
  if not b:return a[:k]
  c=[self.var() for _ in range(min(k,len(a)+len(b)))]
  # Index t stands for at least t. The boundary 0 is true, beyond length false.
  def at(x,t):return self.true if t==0 else (-self.true if t>len(x) else x[t-1])
  for i in range(len(a)+1):
   for j in range(len(b)+1):
    if 0<i+j<=len(c):self.add(-at(a,i),-at(b,j),at(c,i+j))
    if i+j+1<=len(c):self.add(at(a,i+1),at(b,j+1),-at(c,i+j+1))
  return c
 def exact_groups(self,groups,k):
  groups=[g for g in groups if g]
  while len(groups)>1:
   groups.sort(key=len);a,b=groups[:2];groups=groups[2:]+[self.merge_unary(a,b,k+1)]
  a=groups[0] if groups else []
  self.add(self.true if k==0 else (a[k-1] if k<=len(a) else -self.true))
  if k<len(a):self.add(-a[k])
