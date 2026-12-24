"""Combine the independently checked median graph, recursively
assembled lower-stratum graph, and original root proof. Every numerical
external input must be replaced by a nonnumeric proof reference.
Root node labels remain unchanged. The result still needs independent
unconditional replay before being called a proof."""
import gzip,json,time,collections,sys
from pathlib import Path
s=Path('verify_root_stream_fast.py').read_text()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
t=time.monotonic();source='root-condensed-with-median.json.gz';out=sys.argv[1]
orig={}
for l in open(source+'.obligations'):
 i,n,k,v,*P=map(int,l.split());assert n==len(P);orig[i]=(tuple(P),k,v)
ext={}
with gzip.open('root-external-resolved.jsonl.gz','rt')as f:
 for l in f:
  i,r=json.loads(l);P,k,v=orig[i];key=P,k
  if key not in ext or ext[key][0]<v:ext[key]=(v,r)
assert len(orig)==sum(1 for _ in gzip.open('root-external-resolved.jsonl.gz','rt'))
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
mednodes=G['nodes'];med_refs={i:[sid,j]for i,(sid,j,r)in enumerate(mednodes)}
bases={}
def addbase(tag,P,k,v):assert tag in ('static','extreme','budget');q=tag,tuple(P),k;bases[q]=max(bases.get(q,-10**9),v)
for tag,P,k,v in G['base']:addbase(tag,P,k,v)
with gzip.open('root-lower-assembled-bases.json.gz','rt')as f:
 for tag,P,k,v in json.load(f):addbase(tag,P,k,v)
# Pre-read root metadata for exact output IDs.
with gzip.open(source,'rt')as f:
 buf=f.read(100);assert buf.startswith('{"root":');root,_=json.JSONDecoder().raw_decode(buf[len('{"root":'):])
# All root nodes use sid 0 in the compressed source; give them sid 2.
def node_ref(sid,i):
 assert sid==0
 return ['node',*med_refs[i]]if i in med_refs else ['node',2,i]
def subst(r):
 if r[0]=='node':return node_ref(*r[1:])
 assert r[0]=='base'
 _,tag,P,k,v=r;P=tuple(P)
 if tag in ('static','extreme','budget'):addbase(tag,P,k,v);return r
 w,q=ext[P,k];assert w>=v,('unresolved external bound',tag,P,k,v,w)
 return q
def replace(rule):
 tag,*a=rule
 if tag=='ref':return [tag,subst(a[0])]
 if tag=='project':return [tag,*a[:3],subst(a[3])]
 if tag=='opening':return [tag,a[0],subst(a[1])]
 if tag=='branch':return [tag,[m[:-1]+[subst(m[-1])]for m in a[0]]]
 return rule
stats=collections.Counter()
with gzip.open(out,'wt',compresslevel=3)as f:
 f.write('{"root":'+json.dumps(node_ref(*root)[1:])+',"nodes":[')
 first=True
 def emit(row):
  global first
  if not first:f.write(',')
  first=False;f.write(json.dumps(row,separators=(',',':')))
 for row in mednodes:emit(row);stats['median']+=1
 for l in open('root-lower-assembled.jsonl'):emit(json.loads(l));stats['lower']+=1
 for mode,obj in stream_items(source):
  if mode!='node':continue
  sid,i,r=obj
  if i in med_refs:
   ds,dj,q=mednodes[i];assert r['P']==q['P'] and r['k']==q['k'] and r['b']==q['b']
   continue
  r['rule']=replace(r['rule']);emit([2,i,r]);stats['root']+=1
  if stats['root']%100000==0:print('merged',stats,'sec',round(time.monotonic()-t,1),flush=True)
 f.write('],"base":');json.dump([[tag,P,k,v]for (tag,P,k),v in bases.items()],f,separators=(',',':'));f.write('}')
print('COMBINED candidate',stats,'analytic bases',len(bases),'sec',round(time.monotonic()-t,1),flush=True)
