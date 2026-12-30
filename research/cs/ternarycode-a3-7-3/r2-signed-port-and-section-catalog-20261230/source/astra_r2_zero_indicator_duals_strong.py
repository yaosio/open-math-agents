"""Exact rational dual certificate for the R=2 zero-indicator joint bound."""
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
P=list(product(range(4),repeat=2));C2=lambda x:x*(x-1)//2;H=[[28,47,20,5],[29,45,21,5]]
E=np.array([[int(i==k) for i,j in P] for k in range(4)]+[[int(j==k) for i,j in P] for k in range(4)]);A=[];b=[];names=[]
def add(name,q,l,u):A.extend([q,[-x for x in q]]);b.extend([u,-l]);names.extend([name+' upper',name+' lower'])
add('cross pair',[i*j for i,j in P],81,108);add('AAB',[C2(i)*j for i,j in P],27,36);add('ABB',[i*C2(j) for i,j in P],27,36);add('A5 B zero',[int(i==3)*j for i,j in P],0,9);add('B5 A zero',[int(j==3)*i for i,j in P],0,9);add('A5 B pair',[int(i==3)*C2(j) for i,j in P],0,3);add('B5 A pair',[int(j==3)*C2(i) for i,j in P],0,3);add('common five core',[int(i==3 and j==3) for i,j in P],0,1)
A=np.array(A);b=np.array(b);c=np.array([int(i==0 and j==0) for i,j in P]);out=[]
for i,j in product(range(2),repeat=2):
 eq=np.array(H[i]+H[j]);b1=b.copy();b1[3]=-(33+3*i);b1[5]=-(33+3*j);r=linprog(-c,A_ub=A,b_ub=b1,A_eq=E,b_eq=eq,bounds=(0,None),method='highs');assert r.success
 y=[F(float(-x)).limit_denominator(100000) for x in r.ineqlin.marginals];z=[F(float(-x)).limit_denominator(100000) for x in r.eqlin.marginals];assert all(x>=0 for x in y)
 for k in range(16):assert sum(y[t]*int(A[t,k]) for t in range(len(y)))+sum(z[t]*int(E[t,k]) for t in range(len(z)))>=int(c[k])
 ub=sum(y[t]*int(b1[t]) for t in range(len(y)))+sum(z[t]*int(eq[t]) for t in range(len(z)));print(i,j,'outside max exact dual',ub,'floor',ub.numerator//ub.denominator,'terms',[(a,str(x)) for a,x in zip(names,y) if x],[(k,str(x)) for k,x in enumerate(z) if x]);out.append({'type':[i,j],'y':list(map(str,y)),'z':list(map(str,z)),'ub':str(ub),'b':b1.tolist()})
Path('/tmp/a373-astra-r2-zero-duals-strong.json').write_text(json.dumps(out))
