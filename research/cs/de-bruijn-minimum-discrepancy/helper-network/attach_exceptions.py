"""Attach every remaining exceptional forced orbit to the connected
private root network using direct, sorting, and short halo paths.
Exact finite seed construction, no enumeration of 5^N states."""
from roots_global import *
from sort_global import path
from functools import lru_cache
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import decode
def rep(d):
 w=[0]
 for a in d[1:]:w.append((w[-1]-a)%5)
 assert (w[-1]-w[0]-1)%5==d[0]
 return tuple(w)
def phases(w):
 for r in range(len(w)):
  yield w[r:]+tuple((a+1)%5 for a in w[:r])
def normalized_sources(d):
 N=len(d);out=set()
 for u in phases(rep(d)):
  for q in range(5):
   v=tuple((a+q)%5 for a in u)
   for I in (-1,0):
    lift={x%5:x for x in range(I,I+4)}
    if any(a not in lift for a in v):continue
    W=tuple(lift[a]for a in v)
    if sum(W)!=N:continue
    if I in W and I+3 in W and W.index(I+3)<N-1-W[::-1].index(I):continue
    out.add(v)
 assert out,d
 return sorted(out)
class Network:
 def __init__(self,N,bad,R,core,contacts):
  self.N=N;self.bad=bad;self.P=[5**i for i in range(N)];self.colors={};self.codes={}
  self.ck={key(tuple(decode(int(s),N)))for s in core['next']}
  self.block=set(self.ck);self.cover=set(self.ck);self.addpaths=[]
  for h in R:self.add(h)
  for name in ('root-connect-paths','halo-bridges'):
   for Q in json.load(open(f'{name}-{N}.json')):
    for h in Q:self.add(h)
  for C in contacts:
   for h in C['path']:self.add(h)
   for w,z,v,zz in C['nonstar chain']:
    k=key(tuple(w));self.block.add(k)
    if not free(tuple(w)):self.cover.add(k)
  assert not self.block&set(self.colors)
 def code(self,h):return sum(a*p for a,p in zip(h,self.P))
 def add(self,h):
  h=tuple(h);k=key(h);g=(sum(h)-self.N)%5
  if k in self.colors:assert self.colors[k]==g
  self.colors[k]=g;self.codes[self.code(h)]=h
 @lru_cache(None)
 def oracle(self,d):
  if d in extra_color(self.N):return extra_color(self.N)[d],None
  if d in self.bad:return -1,None # ambiguous exceptional choice
  out=[]
  for u in phases(rep(d)):
   if u[0]in u[1:]:continue
   for q in range(5):
    v=tuple((a+q)%5 for a in u);W=word_source(v)
    if W is not None:out.append(((sum(v)-self.N)%5,v,W))
  if not out:return -1,None
  assert len({g for g,v,W in out})==1
  return out[0][0],out[0][1:]
 def allowed(self,h,k=None):
  if not free(h):return False
  k=key(h)if k is None else k;g=(sum(h)-self.N)%5
  if k in self.block:return False
  if k in self.colors:return self.colors[k]==g
  d,_=self.oracle(k)
  return d in(-1,g)
 def sorting(self,k,g):
  d,p=self.oracle(k)
  if d!=g or p is None:return None
  h,W=p;R=[]
  for V in path(W,h[0],threshold=None):
   u=(h[0],)+tuple(a%5 for a in V[1:]);q=key(u);c=(sum(u)-self.N)%5
   if q in self.block or q in self.bad:break
   R.append(u)
   if q in self.colors:
    if self.colors[q]!=c:return None
    return R
  return None
 def connect1(self,h):
  z=self.code(h);k=key(h)
  for i,(x,p)in enumerate(zip(h,self.P)):
   for y in range(5):
    if y==x:continue
    v=self.codes.get(z+(y-x)*p)
    if v is not None and key(v)!=k:return [h,v]
  return None
 def connect2(self,h):
  z=self.code(h);k=key(h)
  for i,(x,p)in enumerate(zip(h,self.P)):
   for y in range(5):
    if y==x:continue
    a=z+(y-x)*p;mid=None;reject=False
    for j,(v,q)in enumerate(zip(h,self.P)):
     if j==i:continue
     for w in range(5):
      if w==v:continue
      t=self.codes.get(a+(w-v)*q)
      if t is None:continue
      if mid is None:
       u=h[:i]+(y,)+h[i+1:]
       uk=key(u)
       if uk==k or not self.allowed(u,uk):reject=True;break
       mid=u,uk
      u,uk=mid
      if key(t)in(k,uk):continue
      return [h,u,t]
     if reject:break
  return None
 def orient(self,u,d,lim):
  n=0;seen={u}
  for v in phases(u):
   for q in range(5):
    h=tuple((a+q)%5 for a in v)
    if h not in seen and (sum(h)-self.N)%5==d:
     yield h;seen.add(h);n+=1
     if n>=lim:return
 def solve(self,exc):
  res=[];missing=[];counts=Counter();st=time.monotonic()
  for no,d in enumerate(sorted(exc-self.cover)):
   candidates={}
   for w in normalized_sources(d):
    for i,x in enumerate(w):
     for y in range(5):
      if y==x:continue
      h=w[:i]+(y,)+w[i+1:]
      if not free(h):continue
      k=key(h);g=(y-x)%5
      if not self.allowed(h,k):continue
      assert g==(sum(h)-self.N)%5
      candidates.setdefault((k,g),(h,w,i))
   done=None
   # A direct target is already colored.
   for (k,g),(h,w,i) in candidates.items():
    if k in self.colors:done=(w,h,i,[],'direct');break
   # A private compatible helper has a proven sorting route.
   if done is None:
    for (k,g),(h,w,i) in candidates.items():
     R=self.sorting(k,g)
     if R is not None:done=(w,h,i,R,'sorting');break
   # Otherwise attach an oriented free halo word.
   if done is None:
    for (k,g),(h,w,i) in candidates.items():
     R=self.connect1(h)
     if R is not None:done=(w,h,i,R,'one edit');break
   if done is None:
    for (k,g),(h,w,i) in candidates.items():
     R=self.connect2(h)
     if R is not None:done=(w,h,i,R,'two edits');break
   # Additional phases preserve its required gap and may expose contacts.
   if done is None:
    for (k,g),(h,w,i) in candidates.items():
     for u in self.orient(h,g,5):
      R=self.connect1(u) or self.connect2(u)
      if R is not None:done=(w,h,i,R,'alternate phase');break
     if done:break
   if done:
    w,h,i,R,how=done
    if R:
     assert key(R[0])==key(h) and (sum(R[0])-sum(h))%5==0
     assert key(R[-1]) in self.colors
     for a,b in zip(R,R[1:]):assert sum(x!=y for x,y in zip(a,b))==1
     for a in R:self.add(a)
    assert key(h)in self.colors and self.colors[key(h)]==(h[i]-w[i])%5
    res.append({'source':w,'helper':h,'i':i,'path':R});counts[how]+=1
   else:
    missing.append(d);counts['miss']+=1
    diagnostics=[]
    for w in normalized_sources(d):
     for i,x in enumerate(w):
      for y in range(5):
       if y==x:continue
       h=w[:i]+(y,)+w[i+1:]
       if not free(h):continue
       k=key(h);g=(y-x)%5;og,pair=self.oracle(k)
       diagnostics.append((i,x,y,g,k,self.colors.get(k),og,k in self.block,key(tuple(a%5 for a in pair[1]))if pair is not None else None))
    print('MISS details',d,'allowed count',len(candidates),'options',diagnostics,flush=True)
   if (no+1)%500==0:print('progress',no+1,counts,'sec',round(time.monotonic()-st,3),flush=True)
  return res,missing,counts
def run(N,pa,pb):
 bad,RK,exc,R=go(N,pa,pb);st=time.monotonic()
 core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'));contacts=json.load(open(f'core-forced-contacts-{N}.json'))
 net=Network(N,bad,R,core,contacts)
 res,missing,C=net.solve(exc)
 print(N,'exception sources',len(exc),'already covered',len(exc&net.cover),'new',len(res),'unattached',len(missing),'counts',C,'network',len(net.colors),'sec',round(time.monotonic()-st,3),flush=True)
 print('miss supports',Counter(sum(x!=0 for x in d)for d in missing),flush=True)
 json.dump({'attach':res,'miss':missing},open(f'exception-attached-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):run(n,pa,pb)
