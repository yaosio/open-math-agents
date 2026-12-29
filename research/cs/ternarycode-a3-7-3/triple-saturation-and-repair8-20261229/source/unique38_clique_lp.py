"""Maximum-size two-slice extension of unique length6 optimum: conflict-clique relaxation."""
from unique38_lift import *
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix
from fractions import Fraction
def model():
 U=[(s,)+w for s in (1,2) for w in V];n=len(U);A=np.array(U);D=np.count_nonzero(A[:,None]!=A[None,:],axis=2)
 adj=[sum(1<<j for j in np.flatnonzero((D[i]<3)&(D[i]>0)).tolist()) for i in range(n)]
 cl=[]
 def BK(R,P,X):
  if not(P|X):
   if len(R)>=2:cl.append(tuple(R))
   return
  Z=P|X;pv=-1;best=-1
  while Z:
   b=Z&-Z;Z-=b;j=b.bit_length()-1;k=(P&adj[j]).bit_count()
   if k>best:best=k;pv=j
  Q=P&~adj[pv]
  while Q:
   b=Q&-Q;Q-=b;j=b.bit_length()-1;BK(R+[j],P&adj[j],X&adj[j]);P-=b;X|=b
 BK([], (1<<n)-1,0)
 rows=[{j:1 for j in q} for q in cl];rhs=[1]*len(rows)
 A0=[(0,)+w for w in W]
 for k,cap in ((1,38),(2,18),(3,9)):
  for cc in combinations(range(7),k):
   for vals in product(range(3),repeat=k):
    base=sum(all(w[j]==v for j,v in zip(cc,vals)) for w in A0);q={i:1 for i,w in enumerate(U) if all(w[j]==v for j,v in zip(cc,vals))}
    if q:rows.append(q);rhs.append(cap-base)
 ii=[];jj=[];vv=[]
 for i,r in enumerate(rows):
  for j,v in r.items():ii.append(i);jj.append(j);vv.append(v)
 mat=csr_matrix((vv,(ii,jj)),shape=(len(rows),n))
 print('vertices',n,'max cliques',len(cl),'rows',len(rows),flush=True)
 return U,rows,rhs,mat
if __name__=='__main__':
 U,rows,rhs,A=model();n=len(U);c=-np.ones(n);t=time.monotonic();r=linprog(c,A_ub=A,b_ub=rhs,bounds=[(0,1)]*n,method='highs');assert r.success
 s=1000000;y=[min(0,round(float(x)*s)) for x in r.ineqlin.marginals];coef=[0]*n
 for w,q in zip(y,rows):
  for j,v in q.items():coef[j]+=w*v
 upper=[min(0,-s-x) for x in coef];b=-sum(a*z for a,z in zip(y,rhs))-sum(upper);assert all(a+z<=-s for a,z in zip(coef,upper))
 ub=Fraction(b,s);print('exact LP upper',ub,float(ub),'seconds',time.monotonic()-t,flush=True)
 json.dump(dict(upper=str(ub),scale=s,y=y,upper_correction=upper),open('/tmp/a373-unique38-clique-lp-certificate.json','w'))
 if ub<62:print('branch refuted by exact rational bound',flush=True);sys.exit(0)
 r=milp(c,integrality=np.ones(n),bounds=Bounds([0]*n,[1]*n),constraints=[LinearConstraint(A,[-np.inf]*len(rows),rhs)],options={'time_limit':45})
 print('MILP',r.status,'value',r.fun,'bound',getattr(r,'mip_dual_bound',None),flush=True)
 if r.x is not None:
  S=[U[i] for i,x in enumerate(r.x) if x>0.5];W0=[(0,)+w for w in W]+S;assert all(d(a,b)>=3 for a,b in combinations(W0,2));print('code size',len(W0),flush=True)
  Path('/tmp/a373-unique38-near.txt').write_text('\n'.join(''.join(map(str,w)) for w in W0)+'\n')
  if len(W0)>=100:Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W0[:100])+'\n');print('ANSWER verified')
