"""Exact grouped unary prefix sums. Reuse one counter for all interval lower
bounds and the global budget, instead of a separate cardinality encoding
on every overlapping interval."""
def clause(F,*lits):
 L=[]
 for x in lits:
  if x is True:return
  if x is False:continue
  L.append(x)
 F.append(L)
def neg(x):return not x if isinstance(x,bool)else -x
def build(F,pool,groups,K,intervals):
 n=len(groups);MAX=K+1
 U=[[pool.id(('prefixcost',g,k))for k in range(1,MAX+1)]for g in range(1,n+1)]
 def x(g,k):
  if k<=0:return True
  if g==0 or k>MAX:return False
  return U[g-1][k-1]
 for g,O in enumerate(groups,1):
  width=len(O)
  for k in range(1,MAX+1):
   y=x(g,k)
   if k>1:clause(F,-y,x(g,k-1))
   for c in range(width+1):
    p=x(g-1,k-c);a=True if c==0 else O[c-1]
    clause(F,neg(p),neg(a),y)
    # if total >=k and current cost <=c, prior >=k-c
    b=False if c==width else O[c]
    clause(F,-y,b,p)
 F.append([-x(n,K+1)])
 for a,b,j in intervals:
  clause(F,x(b+1,j))
  for k in range(1,K+1):clause(F,neg(x(a,k)),x(b+1,k+j))
 return U
