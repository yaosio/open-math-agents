"""Turn exact local pair-interface signatures into linear sign implications."""
from two_center_boundary_consistency import *
from itertools import combinations
var={x:{int(i):v for i,v in sg.items()} for c,x,sg in j['slots']}
X=[x for c,x,sg in j['slots']];idx={x:i for i,x in enumerate(X)}
@lru_cache(None)
def affine(o,mask):
 vals=[z for z in range(16) if mask>>z&1];out=[]
 if not vals:return out
 for m in range(1,16):
  if m&o!=m:continue
  q=(m&vals[0]).bit_count()%2
  if all((m&v).bit_count()%2==q for v in vals):out.append((m,q))
 return out
def linear_proof(sel,four=True):
 sel=list(sel);G={x:{y for y in sel if x!=y and interaction(R[x],R[y])} for x in sel}
 piv={};rows=0
 def add(row,core):
  nonlocal rows
  rows+=1
  while row>>1:
   k=row.bit_length()-1
   if k not in piv:piv[k]=(row,core);return None
   a,b=piv[k];row^=a;core|=b
  if row:return core
 def names(core):return [X[i] for i in range(len(X)) if core>>i&1]
 def put(a,b,mask,prov,old=set()):
  if not mask:return names(prov)
  o=S[R[a]]&S[R[b]]
  for m,rhs in affine(o,mask):
   if (m,rhs) in old:continue
   row=rhs
   for i in range(4):
    if m>>i&1:row^=(1<<var[a][i])^(1<<var[b][i])
   core=add(row,prov)
   if core:return names(core)
  return None
 for a,b in combinations(sel,2):
  A,B=R[a],R[b];o=S[A]&S[B]
  if not o:continue
  base=sum(1<<z for z in boundary(A,B));prov=(1<<idx[a])|(1<<idx[b]);seen=set()
  if not base:return [a,b],rows
  q=put(a,b,base,prov,seen)
  if q:return q,rows
  seen.update(affine(o,base));v=base;vp=prov
  for w in G[a]&G[b]:
   s=sig1(A,B,R[w])
   if s==base:continue
   pr=prov|(1<<idx[w]);q=put(a,b,s,pr,seen)
   if q:return q,rows
   seen.update(affine(o,s));v&=s;vp|=pr
  if four:
   nb=G[a]|G[b]
   for c in nb:
    for d in G[c]&nb:
     if d<=c or c in (a,b) or d in (a,b):continue
     if not ((c in G[a] or d in G[a]) and (c in G[b] or d in G[b])):continue
     s=sig2(A,B,R[c],R[d])
     if s==base:continue
     pr=prov|(1<<idx[c])|(1<<idx[d]);q=put(a,b,s,pr,seen)
     if q:return q,rows
     seen.update(affine(o,s));v&=s;vp|=pr
  q=put(a,b,v,vp,seen)
  if q:return q,rows
 return None,rows
if __name__=='__main__':
 data=[r['q'] for r in json.load(open('/tmp/a373-learned-local-reps.json'))]+[r['minimized'] for r in json.load(open('/tmp/a373-incremental-manifest.json'))]
 for four in [False,True]:
  count=0
  for i,q in enumerate(data):
   t=time.monotonic();core,rows=linear_proof(q,four)
   if core:count+=1
   print(i,'orig',len(q),'four',four,'linear core',len(core) if core else None,'rows',rows,'seconds',round(time.monotonic()-t,4),flush=True)
  print('detected',count,'of',len(data),'four',four,flush=True)
