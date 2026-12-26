"""Extract variable-buffer reservoir core from a verified whole word.
Try cyclic letter orderings (up to global translation), infer all
singleton pair potentials, then test if interval minima are invariant.
Peel each constant-buffer ICR orbit by inverse equal-tail swaps.
This is a structural reuse of an existing word, not a fresh huge search."""
import itertools,json,sys,numpy as np,time
from db_reservoir_domains_fast import domains
def infer(w,n,k):
 L=len(w);m=k**(n-1);W=np.array(w,dtype=np.int16);P=np.zeros((L+1,k),np.int32)
 for a in range(k):P[1:,a]=np.cumsum(W==a)
 # The alphabet order is represented by mapping old symbol->new symbol.
 for perm in itertools.permutations(range(1,k)):
  order=(0,)+perm
  X=P[:,order];H=np.roll(X,1,axis=1)-X;H-=H.min(axis=0)
  r=int(H[0].sum())-n
  # Check all minima common across translates.
  lo=[]
  for j in range(1,k//2+1):
   M=sum(np.roll(H,-b,axis=1)for b in range(j))
   mins=M.min(axis=0)
   if np.any(mins!=mins[0]):break
   lo.append(int(mins[0]))
  else:
   inv={old:new for new,old in enumerate(order)};v=[inv[a]for a in w];s=0
   for a in v[:n]:s=s*k+a
   Q=[];hist=np.zeros((L,k),np.int16);ww=v+v[:n-1]
   for i in range(L):
    Q.append(s)
    for a in ww[i:i+n]:hist[i,a]+=1
    s=s%m*k+ww[(i+n)%L]
   assert s==Q[0] and len(set(Q))==L
   z=H[:-1]-hist;extra=max(0,-int(z.min()))
   r+=extra*k;lo=[l+extra*(j+1)for j,l in enumerate(lo)];z+=extra
   assert np.all(z.sum(axis=1)==r)
   print('compatible',n,k,'order',order,'r',r,'lo',lo,'extra',extra,flush=True)
   yield v,Q,z,r,lo
def peel(v,Q,z,r,lo,n,k):
 L=len(Q);m=k**(n-1);F=lambda s:s%m*k+(s//m+1)%k
 p=dict(zip(Q,Q[1:]+Q[:1]));d={s:tuple(map(int,b))for s,b in zip(Q,z)};ip={t:s for s,t in p.items()}
 O=[];oid={}
 for s in range(L):
  if s in oid:continue
  q=[];a=s
  while a not in oid:oid[a]=len(O);q.append(a);a=F(a)
  assert a==s;O.append(q)
 core=set()
 for o,q in enumerate(O):
  if len({d[s]for s in q})>1:core.add(o);continue
  for s in q:
   u=ip[F(s)]
   if u==s:continue
   assert u%m==s%m
   p[u],p[s]=p[s],p[u];ip[p[u]]=u;ip[p[s]]=s
  assert all(p[s]==F(s)for s in q)
 Q=set(s for o in core for s in O[o]);assert set(p[s]for s in Q)==Q
 pp={s:p[s]for s in Q};dd={s:d[s]for s in Q};rem=set(Q);cyc=[]
 for s in Q:
  t=pp[s];a=(s//m+1)%k;b=t%k
  v=list(dd[s]);v[a]+=1;v[b]-=1;assert tuple(v)==dd[t]
 while rem:
  s=min(rem);q=[s];rem.remove(s);a=pp[s]
  while a!=s:q.append(a);rem.remove(a);a=pp[a]
  cyc.append(q)
 print('variable core',len(core),'of',len(O),'orbits',len(Q),'states',len(cyc),'cycles; short orbit count',sum(len(O[o])<n*k for o in core),flush=True)
 return {'core_orbits':sorted(core),'buffers':dd,'next':pp,'cycles':cyc,'r':r,'lo':lo}
if __name__=='__main__':
 n,k=map(int,sys.argv[1:3]);d=json.load(open(sys.argv[3]));w=d['word']if isinstance(d,dict)else d
 best=None
 for v,Q,z,r,lo in infer(w,n,k):
  C=peel(v,Q,z,r,lo,n,k)
  score=(r,len(C['core_orbits']))
  if best is None or score<best:
   best=score;json.dump(C,open(f'dbseedword-core-{n}-{k}.json','w'))
 print('BEST',best,flush=True)
