"""Exact union relaxation: add all outsiders whose core blockers lie in a selected region."""
import sys,itertools,functools,collections,time,subprocess
from region_clique_lp import bound
from region_odd_lp import bound as odd_bound
from region_lp_branch import solve as lp_branch
from pathlib import Path
src=sys.argv[1]; out=sys.argv[2]; K=int(sys.argv[3]) if len(sys.argv)>3 else 0
a=list(map(int,Path(src).read_text().split()));n,t=a[:2];F=set(a[2:2+n]);V=set(F);p=2+n
for _ in range(t):
 l,r,m=a[p:p+3];p+=3;V.update(a[p:p+l]);p+=l+m
def bad(a,b):return max((a&~b).bit_count(),(b&~a).bit_count())<=1
conf=[0]*2048
for i in range(2048):
 for j in range(i):
  if bad(i,j):conf[i]|=1<<j;conf[j]|=1<<i
def mask(V):return sum(1<<v for v in V)
def ids(m):
 while m:
  b=m&-m;yield b.bit_length()-1;m-=b
def components(V):
 rem=mask(V);Fi=[];B=[]
 while rem:
  c=rem&-rem;seen=0
  while c!=seen:
   delta=c&~seen;seen=c
   for x in ids(delta):c|=conf[x]&rem
  rem&=~c
  if c.bit_count()==1:Fi+=list(ids(c))
  else:B.append(tuple(ids(c)))
 return Fi,B
incumbent={int(x,2)for x in (Path(__file__).resolve().parent/"baseline-198.txt").read_text().split()}
@functools.lru_cache(maxsize=128)
def optimum(W):
 st=time.monotonic();lower=sum(v in incumbent for v in W);u,cert=bound(W)
 if u>lower:
  u2,cert2=odd_bound(W)
  if u2<u:u,cert=u2,cert2
 if u==lower:
  z=sum(1<<i for i,v in enumerate(W)if v in incumbent)
  print('block',len(W),'alpha',lower,'rational clique cover',cert[0]/cert[1],'seconds',time.monotonic()-st,flush=True)
  return lower,z
 print('block',len(W),'lower',lower,'rational upper',u,flush=True)
 seed0=sum(1<<i for i,v in enumerate(W)if v in incumbent)
 stat,r,z,nodes,lp,secs=lp_branch(W,seed0,250,15)
 print('LP branch',stat,r,'nodes',nodes,'LPs',lp,'seconds',secs,flush=True)
 if stat!='UNKNOWN':return r,z
 A=[sum(1<<j for j,w in enumerate(W) if i!=j and bad(v,w))for i,v in enumerate(W)]
 # Standard MIS kernelization (Akiba-Iwata style): degree-2 folding,
 # simplicial inclusion, and closed-neighborhood domination.
 original=A[:];m=(1<<len(W))-1;seed=sum(1<<i for i,w in enumerate(W)if w in incumbent);trail=[];offset=0;initial=m.bit_count()
 while m:
  found=False
  for v in ids(m):
   N=A[v]&m;d=N.bit_count()
   if d<=1 or (d<=4 and all((N&~(1<<u))&~A[u]==0 for u in ids(N))):
    seed&=~(N|1<<v);trail.append(('take',v));offset+=1;m&=~(N|1<<v);found=True;break
   if d==2:
    u,w=list(ids(N));assert not(A[u]>>w&1)
    nn=(A[u]|A[w])&m&~((1<<v)|(1<<u)|(1<<w))
    both=bool(seed>>u&1 and seed>>w&1);seed&=~((1<<v)|(1<<u)|(1<<w));
    if both:seed|=1<<v
    m&=~((1<<u)|(1<<w))
    for x in ids(m&~(1<<v)):
     if nn>>x&1:A[x]|=1<<v
     else:A[x]&=~(1<<v)
    A[v]=nn
    trail.append(('fold',v,u,w));offset+=1;found=True;break
  if found:continue
  for v in ids(m):
   nv=(A[v]&m)|(1<<v)
   for w in ids(A[v]&m):
    nw=(A[w]&m)|(1<<w)
    if not nv&~nw:
     if seed>>w&1:seed=(seed&~(1<<w))|(1<<v)
     m&=~(1<<w);found=True;break
   if found:break
  if not found:break
 kernel=m.bit_count()
 @functools.lru_cache(None)
 def mis(m):
  if not m:return 0,0
  if mis.cache_info().currsize>500000:raise RuntimeError('MIS cap')
  v=-1;d=-1;two=-1
  for u in ids(m):
   k=(A[u]&m).bit_count()
   if k<=1:
    r,z=mis(m&~(A[u]|1<<u));return r+1,z|1<<u
   if k==2:two=u
   if k>d:v,d=u,k
  part=m&-m;seen=0
  while part!=seen:
   delta=part&~seen;seen=part
   for u in ids(delta):part|=A[u]&m
  if part!=m:
   a,x=mis(part);b,y=mis(m&~part);return a+b,x|y
  # Degree-2 rule: if neighbors are adjacent, choose v. If not,
  # a maximum set can be assumed to choose either v or both neighbors.
  if two>=0:
   u,w=list(ids(A[two]&m))
   a,x=mis(m&~(A[two]|1<<two));a+=1;x|=1<<two
   if A[u]>>w&1:return a,x
   b,y=mis(m&~(A[u]|A[w]|1<<u|1<<w));b+=2;y|=(1<<u)|(1<<w)
   return (a,x)if a>=b else (b,y)
  # Adjacent closed-neighborhood containment: the worse vertex may be discarded.
  for u in ids(m):
   nu=(A[u]&m)|(1<<u)
   for w in ids(A[u]&m):
    nw=(A[w]&m)|(1<<w)
    if not nu&~nw:return mis(m&~(1<<w))
  a,x=mis(m&~(1<<v));b,y=mis(m&~(A[v]|1<<v))
  return (a,x) if a>=b+1 else (b+1,y|1<<v)
 start=time.monotonic()
 if kernel:
  rem=list(ids(m));inv={v:i for i,v in enumerate(rem)}
  lines=[str(kernel)]
  for v in rem:
   adj=[inv[w]for w in ids(A[v]&m)];lines.append(str(len(adj))+' '+' '.join(map(str,adj)))
  ss=[inv[v]for v in ids(seed&m)];assert all(not(A[v]&seed)for v in ids(seed&m));lines.append(str(len(ss))+' '+' '.join(map(str,ss)))
  try:q=subprocess.check_output([str(Path(__file__).resolve().parent/'mis_color'),'20000000'],input=('\n'.join(lines)+'\n').encode(),timeout=35).decode().splitlines()
  except subprocess.TimeoutExpired:raise RuntimeError('color time cap')
  stat,rr,nn,seconds=q[0].split()
  if stat!='EXACT':raise RuntimeError('color node cap')
  r=int(rr);z=sum(1<<rem[int(i)]for i in q[1].split());print('color kernel',kernel,'nodes',nn,'seconds',seconds,flush=True)
 else:r,z=0,0
 r+=offset
 for q in reversed(trail):
  if q[0]=='take':z|=1<<q[1]
  else:
   _,v,u,w=q
   if z>>v&1:z=(z&~(1<<v))|(1<<u)|(1<<w)
   else:z|=1<<v
 assert z.bit_count()==r and all(not(original[v]&z)for v in ids(z))
 print('block',len(W),'kernel',kernel,'alpha',r,'MIS memo',mis.cache_info().currsize,'seconds',time.monotonic()-start,flush=True)
 return r,z
def evaluate(V):
 Fi,B=components(V);alpha=len(Fi);records=[];answer=list(Fi)
 if max(map(len,B),default=0)>500:raise RuntimeError('component size cap')
 for W in B:
  r,z=optimum(W);alpha+=r;records.append((W,r));answer.extend(W[i]for i in ids(z))
 return alpha,Fi,records,answer

def write(name,Fi,records):
 with open(name,'w')as f:
  print(len(Fi),len(records),file=f);print(*sorted(Fi),file=f)
  for W,r in records:print(len(W),r,0,file=f);print(*W,file=f)

for step in range(80):
 Fi,B=components(V);F=set(Fi)
 fm=mask(F);X=[(w,frozenset(ids(conf[w]&fm)))for w in range(2048)if w not in V]
 groups=collections.defaultdict(set);zero=set()
 for w,s in X:
  if not s:zero.add(w)
  elif len(s)==1:groups[next(iter(s))].add(w)
 if zero:groups[None]=zero
 # Prefer regions with many candidates but avoid joining large components.
 cm=[mask(c)for c in B];vm=mask(V);big=max(map(len,B),default=0)
 def rank(item):
  f,A=item
  if f is None:return (-1,-len(A))
  touched=0
  for w in A:touched|=conf[w]&vm
  size=len(A)+(touched&fm).bit_count()+sum(len(c)for c,cmask in zip(B,cm)if touched&cmask)
  return (max(big,size),-len(A))
 choices=sorted(groups.items(),key=rank)
 print('step',step,'union',len(V),'groups',len(choices),flush=True)
 done=False
 for f,A in choices[:20]:
  try:r,Fi,records,answer=evaluate(V|A)
  except RuntimeError:continue
  print('region',f,'added',len(A),'alpha',r,flush=True)
  if r>=199:
   assert all(not bad(x,y)for x,y in itertools.combinations(answer,2))
   Path('answer-region.txt').write_text(''.join(f'{x:011b}\n' for x in sorted(answer)))
   raise SystemExit(0)
  assert r==198
  V|=A;incumbent=set(answer);write(out,Fi,records);done=True;break
 if not done:break
 print('EXPANDED',len(V),flush=True)
