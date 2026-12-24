"""Stream the root checkpoint to remove duplicate base contracts,
direct-reference indirections, and chronological isomorphic nodes.
The underlying proof must be independently replayed after compression.
No large uncompressed graph is held in memory.
"""
import json,gzip,collections,sys,time,os
from known_quick import same,normalize
from disk_oracle import degree_key
from projection_bound import below
from chronological_dominance import remember,find as domfind
t=time.monotonic();source=sys.argv[1];outpath=sys.argv[2]
def key(P,k):
 z=degree_key(P,k)
 if k==len(P)+1-k:z=min(z,degree_key(below(P),k))
 return z
raw={}
def gather(w):
 if isinstance(w,list):
  if w and w[0]=='base':
   _,tag,P,k,v=w;P=tuple(P);q=(tag,P,k);raw[q]=max(raw.get(q,0),v)
  else:
   for x in w:gather(x)
 elif isinstance(w,dict):
  for x in w.values():gather(x)
with open(source)as f:
 for line in f:
  sid,i,r=json.loads(line);gather(r)
root_old=(sid,i)
print('raw base',len(raw),'last node',root_old,'sec',time.monotonic()-t,flush=True)
priority={'budget':0,'extreme':0,'static':0,'matching':1,'published-corpus-or-sym':2}
B=collections.defaultdict(list);bm={};bases=[]
for (tag,P,k),v in sorted(raw.items(),key=lambda a:(priority.get(a[0][0],3),-a[1])):
 p,j=normalize(P,k);kb=key(p,j);r=None
 for Q,h,w,rr in B[kb]:
  if w>=v and same(p,j,Q,h):r=rr;break
 if r is None:
  r=['base',tag,P,k,v];B[kb].append((p,j,v,r));bases.append(r[1:])
  if priority.get(tag,3)==0:remember(p,j,v,r)
 bm[tag,P,k]=r
print('base exact dedup',len(raw),'->',len(bases),'sec',time.monotonic()-t,flush=True)
del raw
mapping={};idx=collections.defaultdict(list);skips=collections.Counter();edges={};num=0
def ref(r):
 if r[0]=='base':return bm[r[1],tuple(r[2]),r[3]]
 return mapping[tuple(r[1:])]
def subst(w):
 tag,*a=w
 if tag=='ref':return [tag,ref(a[0])]
 if tag=='project':return [tag,*a[:3],ref(a[3])]
 if tag=='branch':return [tag,[m[:-1]+[ref(m[-1])]for m in a[0]]]
 return w
tmp=outpath+'.jsonl'
with open(source)as f,open(tmp,'w')as out:
 for line in f:
  sid,i,r=json.loads(line);old=(sid,i);P=tuple(r['P']);k=r['k'];v=r['b']+1;p,j=normalize(P,k);kb=key(p,j)
  w=subst(r['rule'])
  if w[0]=='ref':mapping[old]=w[1];skips['ref']+=1;continue
  rr=None
  for Q,h,u,c in B.get(kb,()):
   if u>=v and same(p,j,Q,h):rr=c;break
  if rr is None:
   for Q,h,u,c in idx.get(kb,()):
    if u>=v and same(p,j,Q,h):rr=c;break
  if rr is not None:mapping[old]=rr;skips['iso']+=1;continue
  rr=domfind(p,j,v,40)
  if rr is not None:mapping[old]=rr;skips['dominance']+=1;continue
  rr=['node',0,num];mapping[old]=rr;idx[kb].append((p,j,v,rr))
  remember(p,j,v,rr)
  r['rule']=w;out.write(json.dumps([0,num,r],separators=(',',':'))+'\n')
  refs=[w[4]]if w[0]=='project' else [m[-1]for m in w[1]]if w[0]=='branch' else []
  edges[num]=refs;num+=1
  if num%5000==0:print('kept',num,'skipped',sum(skips.values()),'sec',round(time.monotonic()-t,1),flush=True)
root=mapping[root_old]
# The root conclusion must retain its original rank and antichain,
# even if a stronger earlier claim discharges it.
if root!=['node',0,num-1]:
 r={'P':[0]*16,'k':8,'b':28,'rule':['ref',root]}
 with open(tmp,'a')as out:out.write(json.dumps([0,num,r],separators=(',',':'))+'\n')
 edges[num]=[root];root=['node',0,num];num+=1
needed=set();bb=set();stack=[root]
while stack:
 r=stack.pop()
 if r[0]=='base':bb.add((r[1],tuple(r[2]),r[3]));continue
 i=r[2]
 if i in needed:continue
 needed.add(i);stack.extend(edges[i])
bases=[r for r in bases if (r[0],tuple(r[1]),r[2])in bb]
with gzip.open(outpath,'wt')as f,open(tmp)as rows:
 f.write('{"root":'+json.dumps(root[1:])+',"nodes":[');first=True
 for line in rows:
  i=json.loads(line)[1]
  if i not in needed:continue
  if not first:f.write(',')
  first=False;f.write(line.strip())
 f.write('],"base":');json.dump(bases,f,separators=(',',':'));f.write('}')
with open(outpath+'.obligations','w')as f:
 for i,(tag,P,k,v)in enumerate(bases):
  if priority.get(tag,3)>0:print(i,len(P),k,v,*P,file=f)
print('COMPRESSED',len(mapping),'->',len(needed),'nodes;',len(bases),'used bases',skips,'sec',time.monotonic()-t,flush=True)
