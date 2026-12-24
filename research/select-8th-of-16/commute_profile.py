"""Optimistic commutation screen: all incoming uses must allow the same
inherited exclusions. Ignore sibling ordering and circularity, so the
intersection result is an upper estimate for a shared-node transformation
of this fixed graph using ONLY exact simple one-edge group references.
Also report impossible-to-achieve best-use union as a rough split signal.
No transformed certificate or proof is claimed."""
import collections,time,json,gzip
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
def pairbit(x,y):
 return 1<<(min(x,y)*16+max(x,y))
def refs(x):
 if isinstance(x,list):
  if len(x)==3 and x[0]=='node':yield tuple(x[1:])
  else:
   for a in x:
    if isinstance(a,list):yield from refs(a)
A={};inters={};unions=collections.defaultdict(int);uses=collections.Counter();simple=collections.Counter();counts=collections.Counter()
def add_use(r,m=0):
 uses[r]+=1
 inters[r]=inters.get(r,m)&m
 unions[r]|=m
 if m:simple[r]+=1
t=time.monotonic()
for mode,obj in stream_items('root-topological-exact-cover.json.gz'):
 if mode!='node':continue
 sid,i,r=obj;key=sid,i;P=tuple(r['P']);k=r['k'];b=r['b'];rule=r['rule'];n=len(P)
 B=below(P);edges=sum(x.bit_count()for x in P);groups=[]
 if rule[0]=='grouped':
  for D,U,c,rev,f,rr,ps in rule[1]:
   groups.append(tuple(tuple(z)for z in ps))
   if rr[0]!='node':continue
   target=tuple(rr[1:]);T,h,v,te,gs=A[target]
   if D or U or c or v!=b-1 or len(T)!=n or te!=edges+1:
    add_use(target);continue
   # exact original labels; dual changes orientation but not pair ids
   X=B if rev else P
   mapped=[0]*n
   for x in range(n):mapped[f[x]]=sum(1<<f[y]for y in bits(X[x]))
   if any(a&~q for a,q in zip(mapped,T)):add_use(target);continue
   diff=[(x,y)for x in range(n)for y in bits(T[x]&~mapped[x])]
   if len(diff)!=1:add_use(target);continue
   x,y=diff[0];m=0
   for u in range(n):
    if u in (x,y):continue
    for w in range(u+1,n):
     if w in (x,y) or (T[u]>>w&1) or (T[w]>>u&1):continue
     m|=pairbit(u,w)
   add_use(target,m);counts['simple refs']+=1
 else:
  for rr in refs(rule):add_use(rr)
 A[key]=(P,k,b,edges,groups)
 if len(A)%30000==0:print('scanned',len(A),'simple refs',counts['simple refs'],'seconds',round(time.monotonic()-t,1),flush=True)
def measure(mask,P,groups):
 if not mask:return 0,0
 B=below(P);classes=collections.defaultdict(list)
 for x in range(len(P)):classes[P[x],B[x]].append(x)
 covered={tuple(sorted(((P[x],B[x]),(P[y],B[y]))))for x in range(len(P))for y in range(x+1,len(P))if mask&pairbit(x,y)}
 out=0;forbidden=0
 for g in groups:
  c=sum(tuple(sorted(((P[x],B[x]),(P[y],B[y]))))in covered for x,y in g)
  forbidden+=c;out+=c==len(g)
 return out,forbidden
cnt=collections.Counter()
for key,(P,k,b,e,gs) in A.items():
 if not gs:continue
 for label,mask in [('shared',inters.get(key,0)),('any-use',unions.get(key,0))]:
  g,q=measure(mask,P,gs);cnt[label+' groups']+=g;cnt[label+' queries']+=q;cnt[label+' parents']+=g>0;cnt[label+' whole']+=g==len(gs)
  if label=='shared'and g and uses[key]==1:cnt['shared single-use groups']+=g
print('FINAL',len(A),'simple ref uses',counts['simple refs'],'eligible targets',len(simple),'all-simple targets',sum(uses[x]==simple[x]for x in simple),'results',dict(cnt),'seconds',round(time.monotonic()-t,2))
