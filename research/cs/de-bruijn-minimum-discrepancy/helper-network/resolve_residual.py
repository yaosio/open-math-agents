"""Focused exact paths for the last exceptional source, with a bounded
beam only for discovering a witness (never used as an impossibility proof)."""
from cover_boundary import *
from heapq import nsmallest
def try_residual(net,d):
 opts=[]
 for w in normalized_sources(d):
  for i,x in enumerate(w):
   for y in range(5):
    if y==x:continue
    h=w[:i]+(y,)+w[i+1:];k=key(h);g=(y-x)%5
    if net.allowed(h,k):
     for u in [h]+list(net.orient(h,g,5*net.N)):
      opts.append((u,w,h,i))
 print('candidate oriented starts',len(opts),flush=True)
 # Every allowed orientation and all one/two edit contacts.
 for u,w,h,i in opts:
  q=key(u);g=(sum(u)-net.N)%5
  if q in net.colors:return w,h,i,[],'direct'
  R=net.sorting(q,g) or net.connect1(u) or net.connect2(u)
  if R is not None:return w,h,i,R,'extended phases'
 # Beam paths. Maintain explicit oriented witnesses; private gaps
 # checked independently by the network oracle.
 seen={u for u,w,h,i in opts}
 frontier=[([u],w,h,i)for u,w,h,i in opts]
 for depth in range(1,6):
  nextrow=[];tested=0
  for R,w,h,i in frontier:
   u=R[-1];used={key(v)for v in R}
   for j,x in enumerate(u):
    for y in range(5):
     if x==y:continue
     v=u[:j]+(y,)+u[j+1:]
     if v in seen:continue
     seen.add(v);q=key(v)
     if q in used or not net.allowed(v,q):continue
     g=(sum(v)-net.N)%5;tested+=1
     if q in net.colors:return w,h,i,R+[v],'beam direct'
     # Private normalized repair has a proved path to a root.
     Q=net.sorting(q,g)
     if Q is not None and not ({key(s)for s in Q}&used):
      return w,h,i,R+Q,'beam sorting'
     # Cheap direct oriented lookup first.
     Q=net.connect1(v)
     if Q is not None and not ({key(s)for s in Q}&used):
      return w,h,i,R+Q,'beam one edit'
     # Prefer small support, several symbols, rare marker.
     score=(sum(s!=0 for s in q),-len(set(v)),int(v[0]in v[1:]),len(R))
     nextrow.append((score,R+[v],w,h,i))
  nextrow.sort(key=lambda z:z[0])
  print('beam depth',depth,'valid new states',tested,'retained',min(150,len(nextrow)),flush=True)
  # Try full two-hop halo on the best candidates.
  for score,R,w,h,i in nextrow[:150]:
   used={key(s)for s in R[:-1]};Q=net.connect2(R[-1])
   if Q is not None and not ({key(s)for s in Q}&used):
    return w,h,i,R[:-1]+Q,'beam two edits'
  frontier=[(R,w,h,i)for _,R,w,h,i in nextrow[:150]]
  if not frontier:break
 return None
def solve(N,pa,pb):
 net,core,contacts,miss=load_network(N,pa,pb);st=monotonic()
 data=json.load(open(f'exception-attached-{N}.json'));remaining=[]
 for d0 in miss:
  d=tuple(d0);Q=try_residual(net,d)
  if Q is None:remaining.append(d);print('unresolved',d,flush=True);continue
  w,h,i,R,how=Q
  if R:
   assert key(R[0])==key(h) and (sum(R[0])-sum(h))%5==0
   assert key(R[-1])in net.colors
   for u,v in zip(R,R[1:]):assert sum(a!=b for a,b in zip(u,v))==1
   for u in R:net.add(u)
  assert net.colors[key(h)]==(h[i]-w[i])%5
  data['attach'].append({'source':w,'helper':h,'i':i,'path':R})
  print('resolved',d,how,'path len',len(R),'sec',round(monotonic()-st,3),flush=True)
 data['miss']=remaining
 json.dump(data,open(f'exception-attached-{N}.json','w'))
 print('remaining',len(remaining),'network',len(net.colors),flush=True)
if __name__=='__main__':
 from time import monotonic
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
