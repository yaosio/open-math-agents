import sys,time,itertools
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def build(n,q,threshold,mode='master',compressed=True,packing=True,B=None,L=None):
 P=IDPool();C=CNF();x=lambda i,c:P.id(('x',i,c));eq=lambda i,j:P.id(('eq',min(i,j),max(i,j)))
 for i in range(n):
  C.append([x(i,c)for c in range(q)])
  for a,b in itertools.combinations(range(q),2):C.append([-x(i,a),-x(i,b)])
  for c in range(1,q):C.append([-x(i,c)]+[x(j,c-1)for j in range(i)])
 if mode!='prefix':
  for c in range(q):C.append([x(i,c)for i in range(n)])
 for i in range(n):
  for j in range(i+1,n):
   y=eq(i,j)
   for c in range(q):C.extend([[-y,-x(i,c),x(j,c)],[-x(i,c),-x(j,c),y]])
 # Exact equality of maximal dyadic segments, reused by both square-free and witness constraints.
 cache={}
 def seg(d,s,k):
  if k==0:return eq(s,s+d)
  key=(d,s,k)
  if key in cache:return cache[key]
  t=1<<(k-1);y=P.id(('seg',d,s,k));a=seg(d,s,k-1);b=seg(d,s+t,k-1)
  C.extend([[-y,a],[-y,b],[y,-a,-b]]);cache[key]=y;return y
 def interval(s,d,t,rev=False):
  if not t:return []
  if rev:s=n-(s+d+t)
  if not compressed:return [eq(s+j,s+d+j)for j in range(t)]
  k=t.bit_length()-1;h=1<<k;a=seg(d,s,k);b=seg(d,s+t-h,k);return [a] if a==b else [a,b]
 for s in range(n):
  for l in range(1,(n-s)//2+1):C.append([-y for y in interval(s,l,l)])
 candidates=[[[]for c in range(q)]for g in range(n+1)]
 occupied={}
 for rev in [False,True] if mode in ('extremal','prefix') else [False]:
  for g in range(n+1):
   if B is not None and (n-g if rev else g)>B:continue
   for l in range(2,min(n-g,(n+1)//2,L or n)+1):
    lo=max(0,2*l-1+g-n);hi=min(g,l-2)
    if lo>hi:continue
    W=[]
    for a in range(lo,hi+1):
     b=l-1-a;y=P.id(('w',rev,g,l,a));W.append(y)
     occupied.setdefault((rev,l,g-a),[]).append(y)
     C.extend([[-y,z]for z in interval(g-a,l-1,a,rev)+interval(g,l,b,rev)])
    color_pos=n-g-l if rev else g+l-1
    for c in range(q):
     y=P.id(('z',rev,g,l,c));C.append([-y,x(color_pos,c)]);C.append([-y]+W)
     candidates[n-g if rev else g][c].append(y)
 if packing:
  for (rev,l,s),ys in occupied.items():
   u=P.id(('occ',rev,l,s));C.extend([[-y,u]for y in ys]);C.extend(CardEnc.atmost(ys,bound=1,vpool=P,encoding=EncType.seqcounter).clauses)
   for t in range(s+1,s+l):
    if (rev,l,t)in occupied:C.append([-u,-P.id(('occ',rev,l,t))])
  # Pairwise Hng-Rathke Lemma 2.8, applied to the selected canonical minimal witnesses.
  def phi(a,b):
   if a+1<b and 3*b<=4*a:return 4*a-3*b+2
   if 3*b>4*a and 2*b<3*a:return 1
   if 3*b>2*a and b<a-1:return b
   return 0
  ocache={}
  def oseg(rev,l,s,k):
   key=(rev,l,s,k)
   if key in ocache:return ocache[key]
   if k==0:return P.id(('occ',rev,l,s))if key[:3]in occupied else None
   h=1<<(k-1);a=oseg(rev,l,s,k-1);b=oseg(rev,l,s+h,k-1)
   if a is None:return b
   if b is None:return a
   y=P.id(('oseg',rev,l,s,k));C.extend([[-a,y],[-b,y]]);ocache[key]=y;return y
  for (rev,a,s) in occupied:
   u=P.id(('occ',rev,a,s))
   for b in range(2,(n+1)//2+1):
    if a==b:continue
    t=min(phi(a,b),n+2-2*b-s)
    if t<=0:continue
    k=t.bit_length()-1;h=1<<k
    for y in set([oseg(rev,b,s,k),oseg(rev,b,s+t-h,k)]):
     if y is not None:C.append([-u,-y])
 z=[]
 for g in range(n+1):
  if B is not None and g>B:continue
  for c in range(q):
   adj=[x(i,c)for i in [g-1,g]if 0<=i<n]
   if mode=='extremal':C.append(adj+candidates[g][c])
   else:
    y=P.id(('count',g,c));C.append([-y]+candidates[g][c]);C.extend([[-y,-a]for a in adj]);z.append(y)
 if mode in ('master','prefix'):C.extend(CardEnc.atleast(z,bound=threshold,vpool=P,encoding=EncType.seqcounter).clauses)
 return C,P,x
def check(w,q):
 n=len(w);assert not any(w[i:i+l]==w[i+l:i+2*l]for l in range(1,n//2+1)for i in range(n-2*l+1))
 qq=set();valid=0
 for g in range(n+1):
  for c in map(str,range(q)):
   a=w[:g]+c+w[g:];bad=False
   for l in range(1,(n+1)//2+1):
    for i in range(max(0,g-2*l+1),min(g,n+1-2*l)+1):
     if a[i:i+l]==a[i+l:i+2*l]:
      bad=True
      if l>=2 and i<=g<i+l and not(g and w[g-1]==c)and not(g<n and w[g]==c):qq.add((g,c))
   valid+=not bad
 return len(qq),valid

def check_prefix(w,B,L):
 n=len(w);safe=0
 for g in range(B+1):
  for c in '0123':
   t=w[:g]+c+w[g:]
   if not any(t[i:i+l]==t[i+l:i+2*l]for l in range(1,L+1)for i in range(max(0,g-2*l+1),min(g,len(t)-2*l)+1)):safe+=1
 return safe
if __name__=='__main__':
 B,L,goal,budget=map(int,sys.argv[1:5]);n=B+2*L-1;t=2*B+4-goal
 st=time.time();C,P,x=build(n,4,t,'prefix',True,True,B,L);print('B',B,'L',L,'goal',goal,'n',n,'threshold',t,'vars',P.top,'clauses',len(C.clauses),flush=True)
 with Solver(name='cadical195',bootstrap_with=C.clauses)as s:
  s.conf_budget(budget);z=s.solve_limited();print('result',z,'seconds',time.time()-st,'stats',s.accum_stats(),flush=True)
  if z:
   m=set(s.get_model());w=''.join(str(c)for i in range(n)for c in range(4)if x(i,c)in m);ans=check_prefix(w,B,L);print(w,'actual safe',ans,flush=True);assert ans<goal
  elif z is False:
   print('minimum length if extremal (given enough prefix and H2):',2**goal*(L+1-B)+2*B-1,flush=True)
