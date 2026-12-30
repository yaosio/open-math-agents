"""Sign-aware inward-obligation allocation cuts for exact geometric traces.
Each square subboard contributes a small transportation network; any integral
cover has feasible group allocations by the overlap/shield theorem.
"""
from functools import lru_cache
from maximal_traces import maximal
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
import numpy as np
import sys,json
from pathlib import Path

@lru_cache(None)
def bnd(k):
 N=k-1
 B={y*k+x for x in range(k) for y in range(k) if x in (0,N) or y in (0,N)}
 Q={}
 for P in sorted(B):
  y,x=divmod(P,k)
  for s in [-1,1]:
   for t in [-1,1]:
    X=x+t;Y=y+s*t
    if 0<X<N and 0<Y<N:Q[(P,s)]=Y*k+X
 return sorted(B),Q

@lru_cache(None)
def features(k,mask,sign):
 """Return group endpoint coverage, shields, sign-specific inward hits,
 and owner obligations (P, sign, opposite witness)."""
 N=k-1;B,Q=bnd(k)
 owners=[P for P in B if mask>>P&1]
 S=[];hits=[];O=[]
 for (P,s),q in Q.items():
  if s!=sign:continue
  if mask>>q&1:
   hits.append((P,s))
   if not(mask>>P&1):S.append((P,s))
  if not(mask>>P&1):continue
  # Opposite-sign witnesses for same inward cell.
  y,x=divmod(P,k);v,u=divmod(q,k)
  for BB in B:
   if Q.get((BB,-s))!=q:continue
   # P and BB must lie on the same boundary side two units apart.
   yy,xx=divmod(BB,k)
   if abs(x-xx)+abs(y-yy)!=2:continue
   if not((x==xx and x in (0,N)) or (y==yy and y in (0,N))):continue
   if mask>>BB&1:
    # P, intermediate, BB are pierced. Q cannot be pierced by line.
    mid=(P+BB)//2
    if not (mask>>mid&1):raise AssertionError((k,mask,P,BB))
    if mask>>q&1:raise AssertionError(('bad obligation',k,mask,sign,P,BB))
    O.append((P,s,BB))
 return owners,S,hits,O

def options(n,ms):
 out=[]
 for m in ms:
  A=[];z=m
  while z:
   q=z&-z;z-=q;y,x=divmod(q.bit_length()-1,n);A.append((x,y))
  x0=min(x for x,y in A);x1=max(x for x,y in A)
  y0=min(y for x,y in A);y1=max(y for x,y in A)
  if x0==x1 or y0==y1:signs=(-1,1)
  else:signs=(1,) if max(y for x,y in A if x==x1)>min(y for x,y in A if x==x0) else (-1,)
  out.extend((m,s) for s in signs)
 return out

def solve(n,maxk,verifyfile=None):
 _,ms=maximal(n);opts=options(n,ms);V=len(opts);cost=[1]*V
 ur=[];uc=[];ud=[];rhs=[-1]*(n*n)
 er=[];ec=[];ed=[];eq=[]
 def ub(row,col,val):ur.append(row);uc.append(col);ud.append(val)
 def eqq(row,col,val):er.append(row);ec.append(col);ed.append(val)
 for i,(m,s) in enumerate(opts):
  z=m
  while z:
   bit=z&-z;z-=bit;ub(bit.bit_length()-1,i,-1)
 def opt():
  A=coo_matrix((ud,(ur,uc)),shape=(len(rhs),len(cost))).tocsc()
  E=coo_matrix((ed,(er,ec)),shape=(len(eq),len(cost))).tocsc() if eq else None
  if verifyfile and E is not None and len(cost)==verifyfile['variables']:
   y=np.array(verifyfile['dual_ub'],dtype=np.int64);z=np.array(verifyfile['dual_eq'],dtype=np.int64)
  elif verifyfile:return
  else:
   r=linprog(cost,A_ub=A,b_ub=np.array(rhs),A_eq=E,b_eq=np.array(eq) if eq else None,bounds=(0,None),method='highs')
   print('bound',r.fun,'vars',len(cost),'ub',len(rhs),'eq',len(eq),'entries',len(ud)+len(ed),flush=True)
   if not r.success:return
   y=np.minimum(0,np.rint(r.ineqlin.marginals*10**6)).astype(np.int64);z=np.rint(r.eqlin.marginals*10**6).astype(np.int64) if E is not None else np.zeros(0,dtype=np.int64)
   if E is not None:
    for v in range(V,len(cost)):
     assert E.indptr[v+1]-E.indptr[v]==1
     j=int(E.indices[E.indptr[v]])
     # Flow dual expression z + sum group capacity duals <=0.
     bound=-sum(int(A.data[t])*int(y[A.indices[t]]) for t in range(A.indptr[v],A.indptr[v+1]))
     z[j]=min(z[j],bound)
  assert len(y)==len(rhs) and all(y<=0) and len(z)==len(eq)
  lhs=A.astype(np.int64).T@y
  if E is not None:lhs+=E.astype(np.int64).T@z
  assert all(lhs[V:]<=0)
  denom=max(1,int(max(lhs[:V])));num=sum(int(a)*int(b) for a,b in zip(rhs,y))
  assert all(lhs[:V]<=denom)
  print('exact verified bound',num,'/',denom,'=',num/denom,'ceil',(num+denom-1)//denom,flush=True)
  if verifyfile:
   assert denom==verifyfile['denominator'] and num==verifyfile['numerator'];return
  cert={'n':n,'k':maxk,'variables':len(cost),'dual_ub':y.tolist(),'dual_eq':z.tolist(),'numerator':num,'denominator':denom}
  (Path(__file__).resolve().parents[1]/'scratch-cache'/f'flow-dual-n{n}-k{maxk}.json').write_text(json.dumps(cert))
 opt()
 for k in list(range(3,maxk+1))+([n] if n>maxk else []):
  B,Q=bnd(k);groupkeys=sorted(Q)
  # types of target boundary obligations, with opposite-sign boundary witness.
  cats=[]
  for (P,s),q in Q.items():
   y,x=divmod(P,k)
   for (BB,ss),qq in Q.items():
    if ss!=-s or qq!=q:continue
    yy,xx=divmod(BB,k)
    if abs(x-xx)+abs(y-yy)==2 and ((x==xx and x in (0,k-1)) or (y==yy and y in (0,k-1))):
     cats.append((P,s,BB))
  strip=(1<<k)-1
  for dx in range(n-k+1):
   for dy in range(n-k+1):
    # two capacity inequalities each group: sum flow <= owners-1+shield, <=owners.
    grp={}
    for g in groupkeys:
     grp[g]=(len(rhs),len(rhs)+1);rhs.extend([-1,0])
    occ={}
    for P,s,BB in cats:
     r=len(eq);eq.append(0);occ[(P,s,BB)]=r
     for g in [(P,s),(BB,-s)]:
      v=len(cost);cost.append(0);eqq(r,v,1)
      a,b=grp[g];ub(a,v,1);ub(b,v,1)
    shifts=[(dy+y)*n+dx for y in range(k)]
    for i,(m,s) in enumerate(opts):
     local=sum(((m>>t)&strip)<<(k*y) for y,t in enumerate(shifts))
     if not local:continue
     owners,S,hits,O=features(k,local,s)
     for P in owners:
      for ss in (-1,1):
       if (P,ss) in grp:
        a,b=grp[(P,ss)];ub(a,i,-1);ub(b,i,-1)
     for g in S:ub(grp[g][0],i,-1)
     for o in O:eqq(occ[o],i,-1)
  print('done k',k,'memo',features.cache_info(),flush=True)
  opt()
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),json.loads(Path(sys.argv[3]).read_text()) if len(sys.argv)>3 else None)
