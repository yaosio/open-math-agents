"""Try to connect each verified symbolic core cycle to the connected
canonical root network, with exact star labels and private-colour
oracle. This is a partial seed experiment; it does not yet close
all nonflexible core boundaries or attach every exceptional source."""
from roots_global import *
from functools import lru_cache
from collections import Counter,defaultdict
from sort_global import path
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import decode,encode
from roots_global import go as go_roots
def solve(N,pa,pb,anchor=0):
 bad,RK,exc,R=go_roots(N,pa,pb);st=time.monotonic();colors={};orient={};nonstar_used={}
 def add(h):
  h=tuple(h);k=key(h);g=(sum(h)-N)%5
  assert k not in nonstar_used
  if k in colors:assert colors[k]==g
  colors[k]=g;orient[h]=k
 for h in R:add(h)
 for n in ['root-connect-paths','halo-bridges']:
  for Q in json.load(open(f'{n}-{N}.json')):
   for h in Q:add(h)
 P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 codes={code(h):h for h in orient}
 core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'));Q={int(s)for s in core['next']};Z={int(s):tuple(z)for s,z in core['buffers'].items()}
 ck={key(tuple(decode(s,N)))for s in Q};assert not ck&set(colors)
 def star(d):return tuple(1+(a==anchor)-(a==(anchor+d)%5)for a in range(5))
 starix={tuple(1+(a==A)-(a==(A+d)%5)for a in range(5)):(A,d)for A in range(5)for d in range(5)}
 @lru_cache(None)
 def oracle(d):
  if d in nonstar_used:return None,None
  if d in colors:return colors[d],None
  if d in extra_color(N):return extra_color(N)[d],None
  if d in bad:return -1,None
  w=[0]
  for a in d[1:]:w.append((w[-1]-a)%5)
  w=tuple(w);out=[]
  for r in range(N):
   u=w[r:]+tuple((a+1)%5 for a in w[:r])
   if u[0]in u[1:]:continue
   for q in range(5):
    v=tuple((a+q)%5 for a in u)
    W=word_source(v)
    if W is not None:out.append(((sum(v)-N)%5,v,W))
  if not out:return -1,None
  ds={g for g,v,W in out}
  assert len(ds)==1
  return out[0][0],out[0][1:]
 def allowed(h,avoid=frozenset()):
  if not free(h):return False
  k=key(h);g=(sum(h)-N)%5
  if k in ck or k in nonstar_used or k in avoid:return False
  if k in colors:return colors[k]==g
  d,_=oracle(k)
  return d in (-1,g)
 def sorting_contact(k,d,avoid=frozenset()):
  if k in colors:return []if colors[k]==d else None
  g,pair=oracle(k)
  if g!=d or pair is None:return None
  h,V=pair;b=h[0];R=[]
  for W in path(V,b,threshold=None):
   u=(b,)+tuple(a%5 for a in W[1:]);q=key(u)
   if q in bad or q in ck or q in nonstar_used or q in avoid:break
   if q in colors:
    if colors[q]!=(sum(u)-N)%5:return None
    return R+[u]
   R.append(u)
  return None
 def phase_words(u,d):
  N=len(u)
  for r in range(N):
   v=u[r:]+tuple((a+1)%5 for a in u[:r])
   for q in range(5):
    if (sum(v)+N*q-N)%5==d:yield tuple((a+q)%5 for a in v)
 def halo(u,d,maxphases=2,avoid=frozenset()):
  k=key(u)
  if k in ck or k in nonstar_used or k in avoid:return None
  if k in colors:return []if colors[k]==d else None
  g,pair=oracle(k)
  if g not in (-1,d):return None
  if pair is not None:
   H=sorting_contact(k,d,avoid)
   if H is not None:return H
  # Try a few phases having desired sum. First direct, then two edits.
  for h in itertools.islice(phase_words(u,d),maxphases):
   z=code(h)
   if not allowed(h,avoid):continue
   for i,(x,p) in enumerate(zip(h,P)):
    for y in range(5):
     if y==x:continue
     vcode=z+(y-x)*p
     if vcode in codes:
      v=codes[vcode]
      if key(v)!=k:return [h,v]
   for i,(x,p) in enumerate(zip(h,P)):
    for y in range(5):
     if y==x:continue
     vcode=z+(y-x)*p;mid=None;reject=False
     for j,(a,q) in enumerate(zip(h,P)):
      if i==j:continue
      for b in range(5):
       if a==b:continue
       wcode=vcode+(b-a)*q
       if wcode not in codes:continue
       if mid is None:
        v=h[:i]+(y,)+h[i+1:]
        if not allowed(v,avoid):reject=True;break
        if key(v)==k:reject=True;break
        mid=v
       w=codes[wcode]
       if key(w)==key(mid)or key(w)==k:continue
       return [h,mid,w]
      if reject:break
  return None
 # Constant buffer safety test over all phases, exploiting translation.
 @lru_cache(None)
 def safe(k,z):
  w=[0]
  for a in k[1:]:w.append((w[-1]-a)%5)
  w=tuple(w);hmax=0;lo=N;hi=0
  for r in range(N):
   u=w[r:]+tuple((a+1)%5 for a in w[:r]);H=[u.count(a)for a in range(5)]
   hmax=max(hmax,max(H));lo=min(lo,min(H[a]+H[(a+1)%5]for a in range(5)));hi=max(hi,max(H[a]+H[(a+1)%5]for a in range(5)))
  return min(z)>=0 and sum(z)==5 and hmax+max(z)<=N and all(2<=lo+z[a]+z[(a+1)%5] and hi+z[a]+z[(a+1)%5]<=N+2 for a in range(5))
 def route(u,z,seen,budget):
  k=key(u)
  if k in ck or (k in nonstar_used and nonstar_used[k]!=z):return None
  if (k,z)in seen:return None
  seen.add((k,z));budget[0]-=1
  if budget[0]<0:return None
  if not free(u):
   if z!=(1,1,1,1,1)or not safe(k,z):return None
   for i,x in enumerate(u):
    for y in range(5):
     if x==y:continue
     v=u[:i]+(y,)+u[i+1:];q=key(v)
     if q in ck or not free(v):continue
     d=(y-x)%5;anc=0;zz=tuple(1+(a==anc)-(a==(anc+d)%5)for a in range(5))
     H=halo(v,d,5,frozenset(j for j,z0 in seen))
     if H is not None:return [(u,z,v,zz)],anc,d,H
   return None
  az=starix.get(z)
  if az is not None:
   anc,d=az;H=halo(u,d,5,frozenset(j for j,z0 in seen if j!=k and z0 not in starix))
   if H is not None:return [],anc,d,H
   return None
  # A nonstar bridge must not usurp any reserved private helper orbit.
  if k in colors:return None
  g,_=oracle(k)
  if g!=-1:return None
  if not safe(k,z):return None
  for a in range(5):
   if z[a]>=1:continue
   for b in range(5):
    if z[b]<=1:continue
    zz=list(z);zz[a]+=1;zz[b]-=1;zz=tuple(zz)
    delta=(b-a)%5
    for i,x in enumerate(u):
     v=u[:i]+((x+delta)%5,)+u[i+1:];q=key(v)
     if q in ck or not free(v):continue
     if not safe(q,zz):continue
     if q==k:continue
     R=route(v,zz,seen,budget)
     if R is not None:
      chain,anc,d,H=R
      return [(u,z,v,zz)]+chain,anc,d,H
  return None
 successes=[];allopts=[]
 for ci,cyc in enumerate(core['cycles']):
  opts={}
  for s in cyc:
   w=tuple(decode(s,N));z=Z[s]
   for a in range(5):
    if a==w[0]:continue
    u=(a,)+w[1:];k=key(u)
    if k in ck:continue
    zz=list(z);zz[(w[0]+1)%5]+=1;zz[(a+1)%5]-=1;zz=tuple(zz)
    if not safe(k,zz):continue
    if not free(u)and zz!=(1,1,1,1,1):continue
    opts.setdefault((k,zz),(s,u,zz))
  allopts.append(len(opts));found=None
  for (k,zz),(s,u,zz) in sorted(opts.items(),key=lambda p:(p[0][1]not in starix,p[0][0]not in colors,-sum(x!=0 for x in p[0][0]))):
   R=route(u,zz,set(),[200])
   if R is None:continue
   chain,anc,d,H=R
   blocked={key(W)for W,Z0,V,Z1 in chain}
   if blocked & (set(colors)|{key(v)for v in H}):continue
   for W,Z0,V,Z1 in chain:nonstar_used[key(W)]=Z0
   for v in H:add(v);codes[code(v)]=v
   oracle.cache_clear()
   found={'cycle':ci,'s':s,'t':encode(u),'buffer':list(zz),'nonstar chain':chain,'gap':d,'anchor':anc,'path':[list(v)for v in H]}
   successes.append(found);break
  print(N,'core cycle',ci,'safe options',len(opts),'connected',found is not None,'nonstar len',len(found['nonstar chain'])if found else None,'star path len',len(found['path'])if found else None,'sec',round(time.monotonic()-st,3),flush=True)
 assert not set(colors)&set(nonstar_used)
 print(N,'connected cycles',len(successes),'of',len(core['cycles']),'opts',allopts,'network',len(colors),'nonstar orbits',len(nonstar_used),flush=True)
 json.dump(successes,open(f'core-forced-contacts-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb,1)
