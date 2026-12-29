'''Pentagon smoothing diagnostic. No universal assertion. Canonical internal states only.''' 
import itertools as it,collections,json,time

def get_edges(long):
 if long:n=10;G=[(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)];P=[i+5 for i in range(5) for _ in range(2)]
 else:n=6;G=[(0,1),(0,2),(0,3),(4,5)];P=[4,4,5,5,1,1,2,2,3,3]
 E=[(u+z*n,v+z*n) for z in range(2) for u,v in G]+[(i,i+n) for i in range(n)]+[(u+z*n,2*n+10*z+j) for z in range(2) for j,u in enumerate(P)]
 return E,2*n

def signature(E,k,b):
 out=[]
 for c in (1,0):
  deg=[0]*(k+20);par=list(range(k+20))
  def root(u):
   while par[u]!=u:u=par[u]
   return u
  for i,(u,v) in enumerate(E):
   if b>>i&1!=c:continue
   deg[u]+=1;deg[v]+=1;a,z=root(u),root(v)
   if a==z:return None
   par[a]=z
  if deg[:k]!=[2]*k:return None
  p={}
  for u in range(k,k+20):
   if deg[u]:p.setdefault(root(u),[]).append(u-k)
  if set(p)!={root(u) for u in range(k)} or any(len(v)!=2 for v in p.values()):return None
  out.append(tuple(sorted(tuple(v) for v in p.values())))
 return tuple(out)

def canonical():
 E,k=get_edges(False);S={}
 for b in range(1<<14):
  if (b>>8)&1!=1:continue
  d=[0]*12
  for i,(u,v) in enumerate(E[:14]):
   if b>>i&1:d[u]+=1;d[v]+=1
  if d[0]!=2 or d[6]!=2 or any(not 0<=x<=2 for x in d):continue
  for idx in range(20):
   v=E[14+idx][0];need=2-d[v];j=idx%2
   if j<need:b|=1<<(14+idx)
  s=signature(E,12,b)
  if s:S.setdefault(s,b)
 return S

def longsearch(portbits,target=None):
 E,k=get_edges(True);M=len(E);inter=M-20;I=[sum(1<<i for i,(u,v) in enumerate(E) if t in (u,v)) for t in range(k)]
 out={};nodes=0
 def rec(assigned,red):
  nonlocal nodes;nodes+=1
  while True:
   changed=False;best=0;score=99;need=-1
   for row in I:
    f=row&~assigned;p=2-(row&red).bit_count();q=f.bit_count()
    if not 0<=p<=q:return False
    if q==0:continue
    if not p or p==q:
     assigned|=f
     if p:red|=f
     changed=True;continue
    s=6 if q==4 else 3 if q==3 else 2
    if s<score:score=s;best=f;need=p
   if not changed:break
  if not best:
   s=signature(E,k,red)
   if s:out.setdefault(s,red);return s==target
   return False
  b=best
  while True:
   if b.bit_count()==need and rec(assigned|best,red|b):return True
   if not b:break
   b=(b-1)&best
  return False
 rec(((1<<20)-1)<<inter,portbits<<inter)
 return out,nodes

if __name__=='__main__':
 S=canonical();print('canonical',len(S),flush=True);F=[];success=[];nodes=0;t=time.monotonic()
 for k,(s,b) in enumerate(S.items()):
  B,n=longsearch(b>>14,s);nodes+=n
  if s in B:success.append(dict(short=b,long=B[s]))
  else:F.append(dict(short=b,available=list(B.values())))
  if (k+1)%50==0:print(k+1,'direct',len(success),'fail',len(F),'nodes',nodes,'s',round(time.monotonic()-t,2),flush=True)
 print('FINAL',len(success),len(F),nodes,time.monotonic()-t,flush=True)
 json.dump({'direct':success,'fail':F},open('prism-hamilton/notes/pentagon-direct.json','w'))
