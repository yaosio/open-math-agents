"""Hereditary replacement clique cuts for hypothetical smallest counterexample.
For k<n, any k-square requires k−1 lines. For every replacement trace U in
such subboard, at most n−k of the selected original n−2 lines have their
subboard traces contained in U. This includes empty restrictions.
No general validity claim for a nonminimal failing n.
"""
from affine_traces import traces
from maximal_traces import maximal
from collections import defaultdict
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np
import sys,time

def local_maximal(k):
    arr=sorted(traces(k)[0],key=int.bit_count,reverse=True)
    inv=[[] for _ in range(k*k)]; out=[]
    for m in arr:
        cells=[];z=m
        while z:r=z&-z;z-=r;cells.append(r.bit_length()-1)
        if any(m&x==m for x in inv[min(cells,key=lambda i:len(inv[i]))]):continue
        out.append(m)
        for c in cells:inv[c].append(m)
    return out

def gen(n,depth):
 _,ms=maximal(n);V=len(ms); groups=set()
 # cell coverage matrix - incidence ≤ -1.
 row=[];col=[];data=[];rhs=[-1]*(n*n)
 for i,m in enumerate(ms):
  z=m
  while z:
   b=z&-z;z-=b;row.append(b.bit_length()-1);col.append(i);data.append(-1)
 # choose exactly n−2 lines (only need ≤ since adding distinct lines legal)
 row.extend([len(rhs)]*V);col.extend(range(V));data.extend([1]*V);rhs.append(n-2)
 # Consecutive-level windows give multi-replacement packing inequalities.
 def interval_cuts(k,r,dx,dy):
    N=k-1;M=2*k-1;cut=(1<<k)-1
    offsets=[(dy+y)*n+dx for y in range(k)]
    buckets=[[[0]*M for _ in range(M)] for _ in range(2)]
    empty=0
    for i,m in enumerate(ms):
     local=sum(((m>>t)&cut)<<(k*y) for y,t in enumerate(offsets))
     if not local:empty|=1<<i;continue
     xs=[];ys=[];z=local
     mn=[M,M];mx=[-1,-1]
     while z:
      b=z&-z;z-=b;y,x=divmod(b.bit_length()-1,k)
      for sign,level in enumerate((x-y+N,x+y)):
       mn[sign]=min(mn[sign],level);mx[sign]=max(mx[sign],level)
     for sign in range(2):buckets[sign][mn[sign]][mx[sign]]|=1<<i
    for sign in range(2):
     G=buckets[sign]
     for a in range(M-1,-1,-1):
      for b in range(a,M):
       if a+1<=b:G[a][b]|=G[a+1][b]
       if b-1>=a:G[a][b]|=G[a][b-1]
       g=G[a][b]|empty
       cap=(b-a+2)//2+max(0,r-1)
       if g.bit_count()<=cap or cap>=n-2 or (cap,g) in groups:continue
       groups.add((cap,g));z=g
       while z:
        bit=z&-z;z-=bit;row.append(len(rhs));col.append(bit.bit_length()-1);data.append(1)
       rhs.append(cap)
 before=len(rhs)
 interval_cuts(n,0,0,0)
 print('full board diagonal-window inequalities',len(rhs)-before,flush=True)
 for r in range(1,depth+1):
  k=n-r
  Us=local_maximal(k);inv=[0]*(k*k)
  for j,m in enumerate(Us):
   z=m
   while z:
    b=z&-z;z-=b;inv[b.bit_length()-1]|=1<<j
  full=(1<<len(Us))-1; count0=len(rhs)
  for dx in range(r+1):
   for dy in range(r+1):
    # empty restriction is counted in every clique. Aggregate it separately
    # when building groups to avoid adding all U bits individually.
    group=[0]*len(Us);empty=0;cut=(1<<k)-1
    offsets=[(dy+y)*n+dx for y in range(k)]
    for i,m in enumerate(ms):
     local=sum(((m>>off)&cut)<<(k*y) for y,off in enumerate(offsets))
     if not local:empty|=1<<i;continue
     choices=full
     while local and choices:
      b=local&-local;local-=b;choices &= inv[b.bit_length()-1]
     assert choices
     while choices:
      b=choices&-choices;choices-=b;group[b.bit_length()-1]|=1<<i
    # nonmeeting lines <=r-1
    if empty.bit_count()>=r:
     z=empty
     while z:b=z&-z;z-=b;row.append(len(rhs));col.append(b.bit_length()-1);data.append(1)
     rhs.append(r-1)
    for g in set(group):
     g |= empty
     if g.bit_count()<=r or (r,g) in groups:continue
     groups.add((r,g));z=g
     while z:b=z&-z;z-=b;row.append(len(rhs));col.append(b.bit_length()-1);data.append(1)
     rhs.append(r)
    interval_cuts(k,r,dx,dy)
  print('r',r,'k',k,'local maximal',len(Us),'added',len(rhs)-count0,'entries',len(data),flush=True)
 print('vars',V,'rows',len(rhs),'entries',len(data),flush=True)
 A=coo_matrix((data,(row,col)),shape=(len(rhs),V)).tocsc()
 return A,np.array(rhs),ms
def solve(n,depth,seconds):
 A,b,ms=gen(n,depth)
 res=linprog(np.ones(len(ms)),A_ub=A,b_ub=b,bounds=(0,1),method='highs')
 print('LP',res.message,'objective',res.fun,flush=True)
 if seconds>0 and res.success:
  r=milp(np.ones(len(ms)),integrality=np.ones(len(ms)),bounds=Bounds(0,1),
    constraints=LinearConstraint(A,-np.inf,b),options={'time_limit':seconds,'mip_rel_gap':0})
  print('MILP',r.message,'objective',r.fun,'bound',getattr(r,'mip_dual_bound',None),'nodes',getattr(r,'mip_node_count',None),flush=True)
  if r.x is not None:
   u=0;selected=[ms[j] for j,v in enumerate(r.x) if v>.5]
   for m in selected:u|=m
   assert u==(1<<(n*n))-1 and len(selected)<=n-2
   print('EXACT COVER VERIFIED',selected,flush=True)
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]) if len(sys.argv)>3 else 0)
