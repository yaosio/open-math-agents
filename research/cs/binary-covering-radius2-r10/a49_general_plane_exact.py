"""Exact simple-graph feasibility given disjoint doubled planes, symmetry-grouped branching."""
from collections import Counter
from itertools import product
from math import comb
from functools import lru_cache
import json,time
from a49_general_plane_pack_filter import solve as plane_test,cap
R=json.load(open('a49-general-plane-LP-rem.json'))
# A state is sorted vertices (r, remaining degree, remaining weighted budget or -1, plane group),
# and number of remaining light degree-one vertices.
def search(S,h,P,limit=100000):
 E=sum((i+1)**2*c for i,c in enumerate(h));r=sorted([i+2 for i,c in enumerate(h)for _ in range(c)if i],reverse=True)
 n=len(r);D=[comb(v,2)for v in r];light=h[0];group=[-1]*n;used=set()
 for j,t in enumerate(P):
  for v,k in zip([4,5,6],t):
   for i in [i for i,x in enumerate(r)if x==v and i not in used][:k]:group[i]=j;used.add(i)
 d=[D[i]-(6 if group[i]>=0 else 0)for i in range(n)]
 cost=[-1]*n
 for i,x in enumerate(r):
  if x!=6:continue
  L=cap(S,E,group[i]>=0)
  if L is None:return False,0
  cost[i]=L-20-sum(r[j]-3 for j in range(n)if j!=i and group[i]>=0 and group[j]==group[i])
  if cost[i]<0:return False,0
 # rank6 simple edges have weight r_other-2. Only inequality constraints remain.
 start=tuple(sorted(zip(r,d,cost,group)));nodes=0
 class Limit(Exception):pass
 def eligible(a,b):
  r,d,c,g=a;s,e,k,h=b
  return d>0 and e>0 and (g<0 or g!=h)and(c<0 or c>=s-2)and(k<0 or k>=r-2)
 @lru_cache(None)
 def rec(V,L):
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise Limit
  if L<0:return False
  if not V:return L%2==0
  if any(v[1]>0 and v[1]>L+len(V)-1 for v in V):return False
  # Vertices with no candidate neighbors must spend all their degree on light leaves.
  bounds=[]
  for i,v in enumerate(V):
   c=[w[0]-2 for j,w in enumerate(V)if i!=j and eligible(v,w)]
   mx=min(v[1],len(c))
   if v[2]>=0:
    z=v[2];k=0
    for a in sorted(c):
     if a>z:break
     z-=a;k+=1
    mx=min(mx,k)
   bounds.append(mx)
  if sum(v[1]-b for v,b in zip(V,bounds))>L:return False
  i=min(range(len(V)),key=lambda i:(bounds[i],-V[i][1],V[i][2]))
  u=V[i];U=V[:i]+V[i+1:];r,d,c,g=u
  if bounds[i]==0:return rec(U,L-d)
  # Grouping equal states is exact: vertices with same r,degree,budget and plane
  # group have identical edge constraints in every remaining subproblem.
  groups=Counter(U);opts=[(v,k)for v,k in groups.items()if eligible(u,v)]
  opts.sort(key=lambda z:(z[0][1],z[0][0]),reverse=True)
  forced=max(0,d-L)
  if forced>bounds[i]:return False
  def choose(j,k,spent,counts):
   if k+sum(m for v,m in opts[j:])<forced:return False
   if j==len(opts):
    if k<forced:return False
    W=Counter(groups)
    for v,a in counts:
     if not a:continue
     s,b,w,h=v;W[v]-=a;W[(s,b-1,w if w<0 else w-(r-2),h)]+=a
    Z=tuple(sorted(v for v,m in W.items()for _ in range(m)))
    return rec(Z,L-d+k)
   v,m=opts[j];w=v[0]-2;mx=min(m,d-k,(c-spent)//w if c>=0 and w else m)
   for a in range(mx,-1,-1):
    if choose(j+1,k+a,spent+a*w,counts+[(v,a)]):return True
   return False
  return choose(0,0,0,[])
 try:return rec(start,light),nodes
 except Limit:return None,nodes
if __name__=='__main__':
 out={};report=[]
 for s,H in R.items():
  start=time.monotonic();left=[];caps=0;nodes=0;ex=[]
  for h in H:
   P,_=plane_test(int(s),h)
   ok=False;unknown=False
   for p in P:
    z,n=search(int(s),h,p);nodes+=n
    if z is None:unknown=True;caps+=1
    if z is True:ok=True;break
   if ok or unknown:left.append(h)
   else:ex.append(h)
   report.append({'S':s,'h':h,'kept':ok or unknown,'found':ok,'unknown':unknown})
  print(s,len(H),'->',len(left),'nodes',nodes,'caps',caps,'seconds',round(time.monotonic()-start,3),flush=True)
  out[s]=left
 json.dump(out,open('a49-general-plane-exact-rem.json','w'))
 json.dump(report,open('a49-general-plane-exact-report.json','w'))
