"""Extract an acyclic reachable certificate from the independently
replayed chronological ledger. A lookup uses only earlier verified
sources or explicit published/static base. Unlike the research replay,
it does not retain speculative branches, redundant raw twin moves, or
known-state indirections. Every selected mapping is checked again by
the separate compiler/verifier. This is proof extraction, not a new
unconditional proof of the published table.
"""
import json,gzip,sqlite3,struct,time,collections,sys,zlib
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from projection_bound import add,below,bits,induced,static,TABLE,solved,matching_cost
from static_quick import static
from disk_oracle import normalize,degree_key
from forward_lower import same
from fast_projection import known,cuts
from symmetric_prefix_certificate import eligible_extra,cut_data
from rank2 import exact_extreme
from known_quick import known,same,normalize,add
import faulthandler
faulthandler.dump_traceback_later(180,repeat=True)
db=sqlite3.connect('file:proof-claims.sqlite?mode=ro',uri=True);db.execute('pragma cache_size=-16384')
db.execute("attach database 'file:proof-costs.sqlite?mode=ro' as costdb")
files=dict(db.execute('select id,file from sources'))
ids={f:i for i,f in files.items()}
ledger=json.load(open('root-replay-ledger.json'));assert len(ledger)==len(files)
rank={ids[e['file']]:j for j,e in enumerate(ledger)}
db.execute('create temp table verified_order(src integer primary key, orderid integer)')
db.executemany('insert into verified_order values(?,?)',rank.items())
def load(p):
 with (gzip.open(p,'rt')if p.endswith('.gz')else open(p))as f:return json.load(f)
ndb=sqlite3.connect('file:proof-node-data.sqlite?mode=ro',uri=True)
ndb.execute('pragma cache_size=-16384')
qdb=sqlite3.connect('file:proof-query-index.sqlite?mode=ro',uri=True)
qdb.execute('pragma cache_size=-32768')
@lru_cache(maxsize=2)
def DAG(sid):return load(files[sid])['nodes']
def read_node(sid,i):
 rr=ndb.execute('select data from nodes where src=? and node=?',(sid,i)).fetchone()
 return json.loads(zlib.decompress(rr[0])) if rr else DAG(sid)[i]
def key(P,k):
 z=degree_key(P,k)
 if k==len(P)+1-k:z=min(z,degree_key(below(P),k))
 return z
forward=collections.defaultdict(list)
for f in ('forward-lower.json','forward-median15-sea.json'):
 for P,k,v,src in load(f):
  P,k=normalize(tuple(P),k);forward[key(P,k)].append((P,k,v,f))

@lru_cache(maxsize=80000)
def base(P,k,need):
 if need<=0:return ['base','budget',P,k,need]
 e=exact_extreme(P,k)
 if e is not None and e>=need:return ['base','extreme',P,k,need]
 # First choose cheap analytic bases, not opaque numerical contracts.
 z=static(P,k)
 if z>=need:return ['base','static',P,k,need]
 c=matching_cost(P)
 if c is not None and TABLE[len(P)][k-1]-c>=need:return ['base','matching',P,k,need]
 w=known(P,k,True)
 if w is not None and w>=need:return ['base','published-corpus-or-sym',P,k,need]
 for Q,j,v,f in forward.get(key(P,k),()):
  if v>=need and same(P,k,Q,j):return ['base',f,Q,j,need]
 return None

@lru_cache(maxsize=50000)
def find(P,k,need,before):
 P,k=normalize(P,k)
 r=base(P,k,need)
 if r is not None:return r
 # Earlier proof source only, skip tautological known-state references.
 rows=qdb.execute('select poset,k,v,src,node,score from candidates where key=? and v>=? and orderid<? order by score,orderid,v',(key(P,k),need,before))
 for raw,j,v,sid,i,cost in rows:
  Q=struct.unpack('<'+'H'*(len(raw)//2),raw)
  if same(P,k,Q,j):return ['node',sid,i]
 return None

ext={};nodes=set();t=time.time();counters=collections.Counter();active=set()
checkpoint=Path('minimal-root-cover-checkpoint.jsonl')
def restore_base(w):
 if isinstance(w,list):
  if w and w[0]=='base':
   _,tag,P,k,v=w;P=tuple(P);ext[tag,P,k]=max(ext.get((tag,P,k),0),v)
  else:
   for x in w:restore_base(x)
 elif isinstance(w,dict):
  for x in w.values():restore_base(x)
if checkpoint.exists():
 good=0
 with checkpoint.open('rb') as f:
  for line in f:
   try:sid,i,info=json.loads(line)
   except Exception:break
   nodes.add((sid,i));restore_base(info)
   good+=len(line)
 with checkpoint.open('rb+') as f:f.truncate(good)
 print('RESUMED',len(nodes),'nodes',len(ext),'base contracts',flush=True)
out=checkpoint.open('a')
def use(r):
 if r is None:raise ValueError('missing dependency')
 if r[0]=='base':
  _,tag,P,k,v=r;P=tuple(P)
  ext[tag,P,k]=max(ext.get((tag,P,k),0),v)
 else:node(r[1],r[2])
 return r
def findref(P,k,v,sid):
 r=find(tuple(P),k,v,rank[sid])
 if r is None:raise ValueError(('missing prior',sid,P,k,v))
 return r
def node(sid,i):
 I=(sid,i)
 if I in nodes:return
 assert I not in active;active.add(I)
 try:
  r=read_node(sid,i);P=tuple(r['P']);k=r['k'];b=r['b'];w=r.get('terminal')
  info={'P':P,'k':k,'b':b}
  if w:
   if w is True:
    rr=find(P,k,b+1,rank[sid])
    if rr is None:
     for D,U,S,j,c in cuts(P,k,4):
      if TABLE[S.bit_count()][min(j,S.bit_count()+1-j)-1]+c<=b:continue
      Q=induced(P,S);rr=find(Q,j,b+1-c,rank[sid])
      if rr is not None:
       info['rule']=['project',D,U,c,use(rr)];break
     else:raise ValueError(('no terminal witness',sid,i))
    else:info['rule']=['ref',use(rr)]
   else:
    tag,*a=w
    if tag=='budget':info['rule']=['budget']
    elif tag=='static':info['rule']=['static']
    elif tag=='known':info['rule']=['ref',use(findref(P,k,b+1,sid))]
    elif tag=='projection':
     D,U,c,v=a;S,j,X,Y,c0,Q=cut_data(P,D,U,k);assert c0==c
     info['rule']=['project',D,U,c,use(findref(Q,j,b+1-c,sid))]
    else:raise ValueError(tag)
  else:
   B=below(P);cls=[(P[x],B[x])for x in range(len(P))];groups=collections.defaultdict(list)
   for x,y,dr,j,*w in r['rejects']:groups[tuple(sorted((cls[x],cls[y])))].append((x,y,dr,j,w))
   moves=[];uncovered=set(groups);extra={}
   for rs in groups.values():
    for x,y,dr,j,w in rs:
     if dr<0 and w:
      D,U,c,v,kind,side,h=w
      if kind==1:
       S,j2,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c and c+v==b
       extra[D,U]=(S,j2,X,Y,Q,v,c)
   candidates=[]
   for (D,U),(S,j2,X,Y,Q,v,c) in extra.items():
    cover={g:next(((x,y)for x,y,*_ in rs if eligible_extra(x,y,D,U,S,X,Y)),None) for g,rs in groups.items()}
    cover={g:p for g,p in cover.items() if p is not None}
    if cover:candidates.append((cover,D,U,Q,j2,v,c))
   while candidates and uncovered:
    best=max(range(len(candidates)),key=lambda i:(len(candidates[i][0].keys()&uncovered),-len(candidates[i][3]),-candidates[i][5]))
    cover,D,U,Q,j2,v,c=candidates.pop(best);hit=cover.keys()&uncovered
    if not hit:break
    rr=find(Q,j2,v,rank[sid])
    if rr is None:continue
    rr=use(rr)
    for g in sorted(hit):
     x,y=cover[g];moves.append(['extra',x,y,D,U,c,0,rr])
    uncovered-=hit
   legacyCuts=None
   for g,rs in groups.items():
    if g not in uncovered:continue
    # A single valid reason suffices per twin orbit. Avoid repeating
    # the expensive legacy cut enumeration for every raw permutation.
    choices=[]
    for x,y,dr,j,w in sorted(rs,key=lambda r:0 if r[2]>=0 or r[4] else 1):
     if dr>=0:
      Q=add(P,x,y)if dr==0 else add(P,y,x)
      rr=find(Q,k,b,rank[sid])
      if rr is None:rr=['node',sid,j]
      choices.append(((0 if rr[0]=='base' and rr[1]in ('static','extreme','matching') else 3,len(Q),b),['direct',x,y,dr,rr]))
     elif w:
      D,U,c,v,kind,side,h=w;S,j2,X,Y,c0,Q=cut_data(P,D,U,k);assert c0==c and c+v==b
      if kind==1:rr=find(Q,j2,v,rank[sid]);tag='extra'
      else:
       em=list(bits(S));a,d=em.index(x),em.index(y)
       Q=add(Q,a,d)if side==0 else add(Q,d,a);rr=find(Q,j2,v,rank[sid]);tag='retained'
      if rr is not None:
       priority=0 if rr[0]=='base'and rr[1]in('extreme','static','matching') else 1 if rr[0]=='base' else 2
       choices.append(((priority,len(Q),v),[tag,x,y,D,U,c,side,rr]))
     else:
      # Same cut geometry is reusable for all queries at this state.
      if choices:continue
      if legacyCuts is None:
       legacyCuts=[]
       for D,U,S,j2,c in cuts(P,k,3):
        v=b-c
        if TABLE[S.bit_count()][min(j2,S.bit_count()+1-j2)-1]<v:continue
        S,j2,X,Y,c0,Q=cut_data(P,D,U,k)
        legacyCuts.append((D,U,S,j2,c,v,X,Y,Q,list(bits(S))))
      for D,U,S,j2,c,v,X,Y,Q,em in legacyCuts:
       m=(1<<x)|(1<<y)
       if m&S==m:
        a,d=em.index(x),em.index(y)
        for side,C in enumerate((add(Q,a,d),add(Q,d,a))):
         rr=find(C,j2,v,rank[sid])
         if rr is not None:
          choices.append(((4,len(C),v),['retained',x,y,D,U,c,side,rr]));break
        else:continue
        break
       elif eligible_extra(x,y,D,U,S,X,Y):
        rr=find(Q,j2,v,rank[sid])
        if rr is not None:
         choices.append(((4,len(Q),v),['extra',x,y,D,U,c,0,rr]));break
    if not choices:raise ValueError(('no representative',sid,i,rs[0]))
    _,chosen=min(choices,key=lambda c:c[0]);chosen[-1]=use(chosen[-1]);moves.append(chosen)
   info['rule']=['branch',moves]
  nodes.add(I);out.write(json.dumps([sid,i,info],separators=(',',':'))+'\n')
  if len(nodes)%1000==0:
   out.flush()
   print('reachable',len(nodes),'external',len(ext),'sec',round(time.time()-t,1),flush=True)
 finally:active.remove(I)
sid=next(i for i,f in files.items()if Path(f).name=='prefix-case-0-no.json');r=read_node(sid,0);assert r['P']==[0]*16 and r['k']==8 and r['b']==28
node(sid,0)
out.flush();out.close()
with gzip.open('minimal-root-cover-disk-graph.json.gz','wt')as f:
 f.write('{"root":'+json.dumps([sid,0])+',"nodes":[')
 with checkpoint.open()as rows:
  first=True
  for row in rows:
   if not first:f.write(',')
   first=False;f.write(row.strip())
 f.write('],"base":')
 json.dump([[tag,P,k,v]for (tag,P,k),v in ext.items()],f,separators=(',',':'))
 f.write('}')
print('EXTRACTED root reachable',len(nodes),'external',len(ext),'sec',round(time.time()-t,2),flush=True)
print(collections.Counter(tag for tag,_,_ in ext),flush=True)
