"""Generate sound globally reusable action-graph cuts from causal-chain dual certificates.
For a fixed goal and target L above all smaller-variable maxima, a graph-compatible
certificate U<L rules out every subgraph of its compatible action universe.
Require at least one rule violating the certificate. Numeric LP proposes rational
values only; all chosen cuts checked using exact Fraction arithmetic.
"""
import sys,random,json,time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from rank_sat import BASE,bfs
def cut(n,L,g,forced=(),seed=0):
 rng=random.Random(seed)
 arcs=[(p,e)for p in range(2*n)for e in range(2*n)if p//2!=e//2];N=3*n+1;K=N+len(arcs)
 rows=[];rhs=[];sig=lambda e:1 if e%2 else -1
 for j,(p,e)in enumerate(arcs):
  x=np.zeros(K);x[p]=-1;x[e]+=1;x[2*n+e//2]=sig(e);x[N+j]=-1;rows.append(x);rhs.append(-1)
 for l in range(2*n):
  x=np.zeros(K);x[l]=1;x[2*n+l//2]=sig(l);x[N-1]=-1;rows.append(x);rhs.append(-1)
 c=np.zeros(K);c[N-1]=n
 for i in range(n):c[2*i+(g>>i&1)]-=1;c[2*n+i]-=g>>i&1
 rows.append(c);rhs.append(L-1)
 obj=np.zeros(K)
 for j in range(len(arcs)):obj[N+j]=rng.uniform(.1,1.9)
 forced=set(forced)
 bounds=[(None,None)]*N+[(0,0)if a in forced else(0,None)for a in arcs];bounds[0]=(0,0)
 sol=linprog(obj,A_ub=rows,b_ub=rhs,bounds=bounds,method='highs')
 if sol.status!=0:return None
 for m in (1,100,10000):
  z=[Fraction(float(a)).limit_denominator(m)for a in sol.x[:N]];h=z[:2*n];y=z[2*n:3*n];M=z[-1]
  w=lambda l:1+sig(l)*y[l//2]
  U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))
  if U>L-1 or not all(M>=h[l]+w(l)for l in range(2*n)):continue
  bad=[(p,e)for p,e in arcs if h[p]-h[e]<w(e)]
  if set(bad)&forced:continue
  return {'cut':bad,'bound':str(U),'h':[str(x)for x in h],'y':[str(x)for x in y],'M':str(M)}
 return None
def check(n,L,g,d):
 h=list(map(Fraction,d['h']));y=list(map(Fraction,d['y']));M=Fraction(d['M'])
 w=lambda l:1+(1 if l%2 else -1)*y[l//2]
 U=n*M-sum(h[2*i+(g>>i&1)]for i in range(n))-sum((g>>i&1)*y[i]for i in range(n))
 assert U<L and all(M>=h[l]+w(l)for l in range(2*n))
 assert set(map(tuple,d['cut']))=={(p,e)for p in range(2*n)for e in range(2*n)if p//2!=e//2 and h[p]-h[e]<w(e)}
 return U
def generate(n,L,g,count):
 rng=random.Random(600+n+g);A=[(p,e)for p in range(2*n)for e in range(2*n)if p//2!=e//2]
 t=time.monotonic();out={};sizes=[]
 # Unconditioned cuts, then candidate-specific sparse rule graphs. All cuts
 # valid for this goal whether derived from a heuristic skeleton or not.
 for k in range(count):
  forced=[]if k<count//4 else rng.sample(A,min(len(A),rng.randint(n,4*n)))
  x=cut(n,L,g,forced,k)
  if x is None:continue
  check(n,L,g,x);key=tuple(x['cut']);out[key]=x;sizes.append(len(key))
 print('n',n,'goal',g,'valid unique dual cuts',len(out),'sizes min/avg/max',(min(sizes),sum(sizes)/len(sizes),max(sizes))if sizes else None,'elapsed',time.monotonic()-t,flush=True)
 with open(f'dual-cuts-{n}-{g}.json','w')as f:json.dump(list(out.values()),f)
if __name__=='__main__':
 n,L,g,count=map(int,sys.argv[1:]);generate(n,L,g,count)
