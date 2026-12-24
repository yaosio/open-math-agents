"""Assemble numerical-input-free proof graph for the root's lower
obligations. Same-size terminal references only use an earlier native
stratum (or a previously emitted independently justified fact). Smaller
queries use verified request maps. Every synthetic transfer will be
checked again by the final independent verifier. No published numeric
value is accepted as a terminal proof."""
import sys,json,gzip,collections,sqlite3,struct,time,glob,os
from pathlib import Path
from functools import lru_cache
from projection_bound import below,bits,add,induced,matching_cost,TABLE
from static_quick import static
from rank2 import exact_extreme
from known_quick import normalize,hashp,same
from symmetric_prefix_certificate import cut_data,eligible_extra
from chronological_dominance import inclusion
t=time.monotonic()
conn=sqlite3.connect('file:verified-strata-index.sqlite?mode=ro',uri=True)
native_db=sqlite3.connect('file:native-strata-nodes.sqlite?mode=ro',uri=True)
native_ids={f:i for i,f in native_db.execute('SELECT id,file FROM sources')}
@lru_cache(maxsize=5000)
def read_node(f,i):
 return json.loads(native_db.execute('SELECT data FROM nodes WHERE sid=? AND idx=?',(native_ids[f],i)).fetchone()[0])

@lru_cache(maxsize=16)
def loadD(f):return json.load(open(f))
def key(P,k):return (len(P),k,hashp(P,k))
def readclaims(f):
 d={}
 for l in open(f):
  i,n,k,v,*P=map(int,l.split());assert n==len(P);d[i]=(tuple(P),k,v)
 return d
# Native source stage: no source can assume a same-sized numerical fact
# from its own or a later stage. All smaller facts recurse.
files={}
for stage,flist in [(1,'root-layer2-all-sources.txt'),(2,'root-second-old-sources.txt'),(3,'root-second-correction-sources.txt'),(4,'root-layer4-third-sources.txt'),(5,'root-layer5-fourth-sources.txt'),(6,'root-provenance-sources.txt'),(7,'root-sixth-sources.txt')]:
 for f in Path(flist).read_text().splitlines():files[f]=stage
source_levels={};srcidx=collections.defaultdict(list)
for f,stage in files.items():
 level=int(Path(f.removesuffix('.json')).read_text().split()[1]);source_levels[f]=level
 for i,r in enumerate(loadD(f)['nodes']):
  P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
  if len(P)==level and v>0:srcidx[key(P,k)].append((P,k,v,stage,f,i))
print('indexed native same-size nodes',sum(map(len,srcidx.values())),'sources',len(files),flush=True)
layer_sources={2:Path('root-layer2-all-sources.txt').read_text().splitlines(),3:Path('root-layer3-prior-sources.txt').read_text().splitlines(),4:Path('root-layer4-prior-sources.txt').read_text().splitlines(),5:Path('root-layer5-prior-sources.txt').read_text().splitlines(),6:Path('root-layer6-prior-sources.txt').read_text().splitlines(),7:Path('root-layer7-prior-sources.txt').read_text().splitlines()}
stage_layer={1:2,2:3,3:3,4:4,5:5,6:6,7:7}
class Targets:
 def __init__(self,prefix,sourcefiles=(),reuse=None):
  self.D=readclaims(prefix+'-dedup.txt');self.idx=collections.defaultdict(list)
  for i,(P,k,v)in self.D.items():
   P,k=normalize(P,k);self.idx[key(P,k)].append((i,P,k,v))
  self.maps={}
  for l in open(prefix+'-dom.txt'):
   a=l.split()
   if a[0]=='DROP':self.maps[int(a[1])]=('ref',int(a[3]))
  for l in open(prefix+'-pruned.txt'):
   a=l.split()
   if a[0]=='DIRECT':self.maps[int(a[1])]=('ref',int(a[2]))
   elif a[0]=='PROJECT':self.maps[int(a[1])]=('project',*map(int,a[2:]))
   else:assert a[0]=='KEEP'
  self.roots={}
  for f in sourcefiles:
   d=loadD(f);ids=list(map(int,Path(f+'.ids').read_text().splitlines()))
   assert len(ids)==len(d['roots'])
   for i,j in zip(ids,d['roots']):self.roots[i]=(f,j)
  if reuse:
   old=Path('root-second-old-sources.txt').read_text().splitlines()
   with gzip.open(reuse,'rt')as q:
    for l in q:
     i,ref,_,_=json.loads(l);f=old[ref[0]];self.roots[i]=(f,ref[1])
  assert set(self.D)==set(self.maps)|set(self.roots),(prefix,len(self.D),len(self.maps),len(self.roots),len(set(self.D)-set(self.maps)-set(self.roots)))
 def find(self,P,k,v):
  P,k=normalize(P,k)
  for i,Q,j,w in self.idx.get(key(P,k),()):
   if w>=v and same(P,k,Q,j):return i
  return None
L={1:Targets('root-remaining',layer_sources[2]),2:Targets('root-layer2-fixed',Path('root-second-correction-sources.txt').read_text().splitlines(),reuse='root-second-fixed-expanded.maps.gz'),3:Targets('root-layer3',Path('root-layer4-third-sources.txt').read_text().splitlines()),4:Targets('root-layer4',Path('root-layer5-fourth-sources.txt').read_text().splitlines()),20:Targets('root-provenance',Path('root-provenance-sources.txt').read_text().splitlines()),6:Targets('root-layer6',Path('root-sixth-sources.txt').read_text().splitlines())}
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
est=collections.defaultdict(list);bases={};med={}
def record(P,k,v,r):
 P,k=normalize(tuple(P),k);est[key(P,k)].append((P,k,v,r));return r
def established(P,k,v):
 P,k=normalize(P,k)
 for Q,j,w,r in est.get(key(P,k),()):
  if w>=v and same(P,k,Q,j):return r
 return None
for tag,P,k,v in G['base']:
 P=tuple(P);bases[tag,P,k]=max(bases.get((tag,P,k),0),v);record(P,k,v,['base',tag,P,k,v])
for sid,i,r in G['nodes']:
 P=tuple(r['P']);k=r['k'];v=r['b']+1;rr=['node',sid,i];med[sid,i]=rr;record(P,k,v,rr)
median_root=['node',*G['root']]
del G
nextid=0;counts=collections.Counter();active=set()
resume='--resume' in sys.argv
if resume and Path('root-lower-assembled.jsonl').exists():
 good=0
 with open('root-lower-assembled.jsonl','rb')as old:
  while True:
   line=old.readline()
   if not line:break
   try:sid,i,r=json.loads(line)
   except json.JSONDecodeError:break
   assert sid==1 and i==nextid
   tag,*a=r['rule']
   refs=[a[0]]if tag=='ref' else [a[3]]if tag=='project' else [a[1]]if tag=='opening' else [a[0]]if tag=='adjacent-median' else [m[-1]for m in a[0]]if tag=='branch'else []
   for rr in refs:
    if rr[0]=='base':
     _,tt,P,k,v=rr;assert tt in ('static','extreme','budget');P=tuple(P)
     bases[tt,P,k]=max(bases.get((tt,P,k),-10**9),v)
     record(P,k,v,rr)
    elif rr[1]==1:assert rr[2]<i
   record(tuple(r['P']),r['k'],r['b']+1,['node',sid,i]);counts[tag]+=1
   nextid+=1;good=old.tell()
 with open('root-lower-assembled.jsonl','rb+')as old:old.truncate(good)
 print('RESUME restored chronological nodes',nextid,'analytic bases',len(bases),flush=True)
out=open('root-lower-assembled.jsonl','a' if resume else 'w')
def base(tag,P,k,v):
 r=established(P,k,v)
 if r:return r
 P=tuple(P);bases[tag,P,k]=max(bases.get((tag,P,k),-10**9),v)
 return record(P,k,v,['base',tag,P,k,v])
def analytic(P,k,v):
 P,k=normalize(tuple(P),k)
 if v<=0:return base('budget',P,k,v)
 e=exact_extreme(P,k)
 if e is not None and e>=v:return base('extreme',P,k,v)
 if static(P,k)>=v:return base('static',P,k,v)
 return None
def emit(P,k,v,rule,force=False):
 global nextid
 P=tuple(P)
 if not force:
  r=established(P,k,v)
  if r:return r
 if rule[0]=='ref':return record(P,k,v,rule[1])
 i=nextid;nextid+=1;rr=['node',1,i]
 out.write(json.dumps([1,i,dict(P=P,k=k,b=v-1,rule=rule)],separators=(',',':'))+'\n')
 counts[rule[0]]+=1
 if i%2000==0:
  out.flush();print('assembled lower',i,'analytic bases',len(bases),'sec',round(time.monotonic()-t,1),flush=True)
 return record(P,k,v,rr)
@lru_cache(None)
def derived(n,k,v):
 P=(0,)*n;a=established(P,k,v)
 if a:return a
 if n==15 and k==8 and v<=27:
  return emit(P,k,27,['adjacent-median',median_root])
 if n==15 and k==7 and v<=26:
  return emit(P,k,26,['project',0,1<<14,1,median_root])
 if n==16 and k==8 and v<=28:
  return emit(P,k,28,['project',0,1<<15,1,derived(15,8,27)])
 raise ValueError(('unknown derived',n,k,v))
def opening(P,k,v,path,r):
 return emit(P,k,v,['opening',path,r])
def source_exact(P,k,v,maxstage):
 P,k=normalize(P,k)
 for Q,j,w,s,f,i in srcidx.get(key(P,k),()):
  if s<maxstage and w>=v and same(P,k,Q,j):return proofnode(f,i)
 return None
def mapped(P,k,v,layer):
 P,k=normalize(P,k);h=struct.pack('<Q',hashp(P,k))
 for i,w,a in conn.execute('SELECT id,v,P FROM req WHERE layer=? AND n=? AND k=? AND h=? AND v>=? ORDER BY v',(layer,len(P),k,h,v)):
  Q=struct.unpack('<'+'H'*len(P),a)
  if not same(P,k,Q,k):continue
  r=json.loads(conn.execute('SELECT payload FROM maps WHERE layer=? AND id=?',(layer,i)).fetchone()[0])
  tag,*x=r
  if tag=='median-node':return ['node',*x]
  if tag=='median-base':tt,Q,j,w=x;return base(tt,tuple(Q),j,w)
  if tag=='derived':return derived(*x)
  if tag=='static':return analytic(P,k,v)
  if tag=='extreme':return analytic(P,k,v)
  if tag=='target':return target(layer,x[0])
  if tag=='repair-target':return target(20,x[0])
  if tag=='repair-source':return proofnode(x[0],x[1])
  if tag in ('source','stratum-node'):
   sid,j=x;fn=layer_sources[layer][sid]
   a=read_node(fn,j);assert len(normalize(tuple(a['P']),a['k'])[0])==source_levels[fn],('invalid promoted numeric terminal',fn,j)
   return proofnode(fn,j)
  raise ValueError(('unknown request map',r))
 return None
def resolve(P,k,v,f):
 P,k=normalize(tuple(P),k)
 a=established(P,k,v) or analytic(P,k,v)
 if a:return a
 stage=files[f];level=source_levels[f]
 if len(P)==level:
  # Native same-size knowns must come from earlier proof sources.
  a=source_exact(P,k,v,stage)
  if a:return a
  # A derived antichain transfer is also independently available.
  if P==(0,)*len(P) and ((len(P)==15 and ((k==7 and v<=26)or(k==8 and v<=27)))or(len(P)==16 and k==8 and v<=28)):
   return derived(len(P),k,v)
  raise ValueError(('same-size known missing earlier exact proof',P,k,v,f))
 assert len(P)<level,(P,k,v,level,f)
 # Matching reductions in the extraction may turn the original
 # request into an antichain with increased budget.
 c=matching_cost(P)
 if c and TABLE[len(P)][k-1]>=v+c:
  r=resolve((0,)*len(P),k,v+c,f)
  return opening(P,k,v,[(i,j)for i,row in enumerate(P)for j in bits(row)],r)
 a=mapped(P,k,v,stage_layer[stage])
 if a:return a
 a=source_exact(P,k,v,8)
 if a:return a
 for l,M in L.items():
  i=M.find(P,k,v)
  if i is not None:return target(l,i)
 raise ValueError(('unresolved lower request',P,k,v,f))
@lru_cache(None)
def target(l,i):
 token=('target',l,i);assert token not in active,('target cycle',token);active.add(token)
 try:
  M=L[l];P,k,v=M.D[i]
  a=established(P,k,v) or analytic(P,k,v)
  if a:return a
  if i in M.maps:
   tag,*args=M.maps[i]
   if tag=='project':
    D,U,c,r=args;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c
    out=analytic(Q,j,v-c)if r<0 else target(l,r)
    assert out is not None
    return emit(P,k,v,['project',D,U,c,out])
   assert tag=='ref';r=args[0]
   out=analytic(P,k,v)if r<0 else target(l,r);assert out
   return emit(P,k,v,['ref',out])
  f,j=M.roots[i];return proofnode(f,j)
 finally:active.remove(token)
@lru_cache(None)
def proofnode(f,i):
 token=('node',f,i);assert token not in active,('proof cycle',token);active.add(token)
 try:return proofnode_inner(f,i)
 finally:active.remove(token)
# Copy the proven native-to-graph extraction rule, preserving all first
# comparison orbit coverage. Replace all lower-bound calls by resolve.
s=Path('assemble_median_compact.py').read_text();a=s[s.index('def proofnode(f,i,layer,cover):'):s.index("root=proofnode('no14-root-proof.json'")]
a=a.replace("r=loadD(f)['nodes'][i]","r=read_node(f,i)")
a=a.replace('def proofnode(f,i,layer,cover):','def proofnode_inner(f,i):\n cover=True')
a=a.replace('resolve(P,k,v,layer)','resolve(P,k,v,f)').replace('resolve(Q,j,v-c,layer)','resolve(Q,j,v-c,f)').replace('resolve(Q,j2,v0,layer)','resolve(Q,j2,v0,f)').replace('proofnode(f,j,layer,cover)','proofnode(f,j)')
exec(a)
def rootplan(P,k,v,r):
 P,k=normalize(tuple(P),k);tag,*a=r
 if tag=='target':
  Q,j,w=a;i=L[1].find(tuple(Q),j,w);assert i is not None;return target(1,i)
 if tag=='median-proof':return a[0]
 if tag=='derived15':return derived(15,*a)
 if tag=='analytic':return analytic(P,k,v)
 assert tag.startswith('opening'),r
 Q,j,w,path,*rest=a;Q=tuple(Q)
 if tag=='opening-target':R,h,u=rest;i=L[1].find(tuple(R),h,u);assert i is not None;rr=target(1,i)
 else:rr=rootplan((0,)*len(Q),j,w+len(path),rest[0])
 return opening(Q,j,w,path,rr)
orig=readclaims('root-condensed-with-median.json.gz.obligations')
with gzip.open('root-remaining-needs.txt.maps.gz','rt')as f:plans=json.load(f)
with gzip.open('root-external-resolved.jsonl.gz','wt',compresslevel=3)as f:
 for z,(i,r)in enumerate(plans):
  P,k,v=orig[i]
  try:a=rootplan(P,k,v,r)
  except Exception as e:
   print('ERROR resolving root id',i,P,k,v,r,repr(e),flush=True);raise
  assert a
  f.write(json.dumps([i,a],separators=(',',':'))+'\n')
  if (z+1)%2000==0:print('root bases resolved',z+1,'new nodes',nextid,'sec',round(time.monotonic()-t,1),flush=True)
out.close()
with gzip.open('root-lower-assembled-bases.json.gz','wt')as f:json.dump([[tag,P,k,v]for (tag,P,k),v in bases.items()],f,separators=(',',':'))
print('ALL ROOT EXTERNAL INPUTS RESOLVED',len(plans),'new nodes',nextid,'analytic bases',len(bases),counts,'sec',round(time.monotonic()-t,1),flush=True)
