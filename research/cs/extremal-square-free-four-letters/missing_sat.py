import sys,time,itertools
from pysat.formula import CNF,IDPool
from pysat.solvers import Solver
from itertools import permutations
TYPES=[[(0,1)],[(0,1),(0,2)],[(0,2),(1,2)],[(0,1),(2,3)],[(0,1),(1,2),(0,2)],[(0,2),(0,3),(1,2)]]
def model(n,missing):
 v=IDPool();C=CNF(); x=lambda i,c:v.id(('x',i,c));eq=lambda i,j:v.id(('eq',min(i,j),max(i,j)))
 for i in range(n):
  C.append([x(i,c) for c in range(4)])
  for a,b in itertools.combinations(range(4),2):C.append([-x(i,a),-x(i,b)])
 for c in range(4):C.append([x(i,c)for i in range(n)])
 for i in range(n):
  for j in range(i+1,n):
   y=eq(i,j)
   for c in range(4):
    C.extend([[-y,-x(i,c),x(j,c)],[-x(i,c),-x(j,c),y]])
 for s in range(n):
  for l in range(1,(n-s)//2+1):C.append([-eq(s+k,s+l+k)for k in range(l)])
 for a,b in permutations(range(4),2):
  if (a,b)in missing:
   for i in range(n-1):C.append([-x(i,a),-x(i+1,b)])
  else:
   W=[]
   for i in range(n-1):
    y=v.id(('edge',i,a,b));C.extend([[-y,x(i,a)],[-y,x(i+1,b)]]);W.append(y)
   C.append(W)
 minimum=[a for a in range(4)if not any(b==a for u,b in missing)]
 maximum=[a for a in range(4)if not any(u==a for u,b in missing)]
 for i in [0,1]:C.append([x(i,a)for a in minimum])
 for i in [n-2,n-1]:C.append([x(i,a)for a in maximum])
 done=set()
 def witness(d,i,l,c):
  y=v.id(('w',d,i,l,c))
  if y in done:return y
  done.add(y)
  if d==1:
   C.append([-y,x(i+l,c)])
   C.extend([[-y,eq(i+1+j,i+l+1+j)]for j in range(l-1)])
  else:
   C.append([-y,x(i-l,c)])
   C.extend([[-y,eq(i-2*l+1+j,i-l+1+j)]for j in range(l-1)])
  return y
 for a,b in missing:
  for i in range(n):
   C.append([-x(i,a)]+[witness(1,i,l,b)for l in range(2,(n-i)//2+1)])
   C.append([-x(i,b)]+[witness(-1,i,l,a)for l in range(2,(i+1)//2+1)])
 return C,v,x
def squarefree(w):
 return not any(w[i:i+l]==w[i+l:i+2*l]for l in range(1,len(w)//2+1)for i in range(len(w)-2*l+1))
def verify(w,missing):
 assert squarefree(w) and set(w)==set('0123')
 assert {(a,b) for a,b in permutations(range(4),2) if str(a)+str(b) not in w}==set(missing)
 for a,b in missing:
  for i,c in enumerate(w):
   if c==str(a):assert not squarefree(w[:i+1]+str(b)+w[i+1:])
   if c==str(b):assert not squarefree(w[:i]+str(a)+w[i:])
 return True
if __name__=='__main__':
 t=int(sys.argv[1]);start=int(sys.argv[2]);end=int(sys.argv[3]);budget=int(sys.argv[4])
 for n in range(start,end+1):
  st=time.time();C,v,x=model(n,TYPES[t])
  with Solver(name='cadical195',bootstrap_with=C.clauses)as s:
   s.conf_budget(budget);z=s.solve_limited();
   print(t,n,z,'nv',v.top,'clauses',len(C.clauses),'secs',round(time.time()-st,3),flush=True)
   if z:
    m=set(s.get_model());w=''.join(str(c)for i in range(n)for c in range(4)if x(i,c)in m)
    print('COUNTEREXAMPLE',w,verify(w,TYPES[t]),flush=True);break
