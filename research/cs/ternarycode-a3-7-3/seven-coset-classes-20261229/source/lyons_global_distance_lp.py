"""Use Lyons's global margin constraints as exact linear inequalities on
distance distribution. Rational dual check of numerical LP, where available."""
from math import comb
from fractions import Fraction
import json,numpy as np
from scipy.optimize import linprog
R=json.load(open('/tmp/a373-lyons-marginal-tables.json'));M1=[sum(a*a for a in r) for r in R['types']];M2=[R['min'],R['max']]
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(j,d):return sum((-1)**a*2**(j-a)*C(d,a)*C(7-d,j-a) for a in range(j+1))
A=[];B=[]
for j in range(1,8):A.append([-2*K(j,d) for d in range(3,8)]);B.append(100*K(j,0))
for j,minv,maxv in [(1,min(M1),max(M1)),(2,min(M2),max(M2))]:
 row=[2*C(7-d,j) for d in range(3,8)];A.append(row);B.append(C(7,j)*(maxv-100));A.append([-x for x in row]);B.append(-C(7,j)*(minv-100))
# Earlier guaranteed integer lower E3≥769, plus nonnegativity
A.append([-1,0,0,0,0]);B.append(-769)
for j in range(5):
 for s in (1,-1):
  c=[s*int(k==j) for k in range(5)];r=linprog(c,A_ub=A,b_ub=B,A_eq=[[1]*5],b_eq=[4950],bounds=[(0,None)]*5,method='highs')
  if not r.success:print('status',r.status);continue
  # Dual for primal min: ub multipliers <=0, equality unrestricted, lower x>=0.
  d=[Fraction(float(x)).limit_denominator(1000000) for x in r.ineqlin.marginals];y=Fraction(float(r.eqlin.marginals[0])).limit_denominator(1000000)
  good=all(x<=0 for x in d) and all(sum(d[i]*A[i][k] for i in range(len(A)))+y<=c[k] for k in range(5))
  v=sum(d[i]*B[i] for i in range(len(A)))+4950*y
  print('E'+str(j+3),'min' if s==1 else 'max',float(v)*s,'exact',str(v*s),good,'point',[round(x,3) for x in r.x],flush=True)
