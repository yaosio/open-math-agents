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
