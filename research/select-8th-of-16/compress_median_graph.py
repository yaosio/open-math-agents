"""Remove direct-reference indirections and merge chronological
isomorphic claims. Recheck the resulting proof independently.
No substitution ever points to a later proof node."""
import gzip,json,sys,collections,time
from disk_oracle import degree_key
from known_quick import normalize,same
from chronological_dominance import remember,find as domfind
from projection_bound import below
t=time.monotonic()
with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
def key(P,k):
 z=degree_key(P,k)
 if k==len(P)+1-k:z=min(z,degree_key(below(P),k))
 return z
# Analytic base isomorphism classes, strongest first. A base proof has
# no dependencies, so replacing it by a stronger equivalent is safe.
B=collections.defaultdict(list);bm={};base=[]
for tag,P,k,v in sorted(G['base'],key=lambda a:-a[3]):
 P=tuple(P);p,j=normalize(P,k);kb=key(p,j);r=None
 for Q,h,w,rr in B[kb]:
  if w>=v and same(p,j,Q,h):r=rr;break
 if r is None:
  r=['base',tag,P,k,v];B[kb].append((p,j,v,r));base.append(r[1:]);remember(p,j,v,r)
 bm[tag,P,k]=r
mapping={};out=[];idx=collections.defaultdict(list);skips=collections.Counter()
def ref(r):
 if r[0]=='base':return bm[r[1],tuple(r[2]),r[3]]
 return mapping[tuple(r[1:])]
def subst(w):
 tag,*a=w
 if tag=='ref':return [tag,ref(a[0])]
 if tag=='opening':return [tag,a[0],ref(a[1])]
 if tag=='project':return [tag,*a[:3],ref(a[3])]
 if tag=='branch':return [tag,[m[:-1]+[ref(m[-1])]for m in a[0]]]
 return w
for sid,i,r in G['nodes']:
 old=(sid,i);P=tuple(r['P']);k=r['k'];v=r['b']+1;p,j=normalize(P,k);kb=key(p,j)
 w=subst(r['rule'])
 if w[0]=='ref':
  mapping[old]=w[1];skips['ref']+=1;continue
 rr=None
 for Q,h,u,c in B.get(kb,()):
  if u>=v and same(p,j,Q,h):rr=c;break
 if rr is None:
  for Q,h,u,c in idx.get(kb,()):
   if u>=v and same(p,j,Q,h):rr=c;break
 if rr is not None:
  mapping[old]=rr;skips['iso']+=1;continue
 rr=domfind(p,j,v,40)
 if rr is not None:mapping[old]=rr;skips['dominance']+=1;continue
 r=dict(r,rule=w);rr=['node',0,len(out)];mapping[old]=rr;remember(p,j,v,rr)
 out.append([0,len(out),r]);idx[kb].append((p,j,v,rr))
 if len(out)%5000==0:print('kept',len(out),'skipped',sum(skips.values()),'sec',round(time.monotonic()-t,1),flush=True)
root=mapping[tuple(G['root'])]
if root!=['node',0,len(out)-1]:
 out.append([0,len(out),dict(P=[0]*14,k=7,b=24,rule=['ref',root])]);root=['node',0,len(out)-1]
# Remove orphaned claims after merging.
byid={i:r for _,i,r in out};needed=set();bb=set()
def visit(r):
 if r[0]=='base':bb.add((r[1],tuple(r[2]),r[3]));return
 i=r[2]
 if i in needed:return
 needed.add(i);w=byid[i]['rule'];tag,*a=w
 if tag=='ref':visit(a[0])
 elif tag=='opening':visit(a[1])
 elif tag=='project':visit(a[3])
 elif tag=='branch':
  for m in a[0]:visit(m[-1])
visit(root)
out=[a for a in out if a[1]in needed]
base=[a for a in base if (a[0],tuple(a[1]),a[2])in bb]
with gzip.open(sys.argv[2],'wt')as f:json.dump(dict(root=root[1:],nodes=out,base=base),f,separators=(',',':'))
print('COMPRESSED',len(G['nodes']),'->',len(out),'nodes;',len(G['base']),'->',len(base),'bases',skips,'sec',round(time.monotonic()-t,1),flush=True)
