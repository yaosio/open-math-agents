"""Independent, demand-driven lower-certificate dependency audit.
Unlike lookup of a previously exported contract value, every derived NO
requirement is justified by recursively checking a concrete proof node.
Active recursion detects circular support. The only trusted base is the
published oracle/symmetric bounds, previously independently verified
forward propagation, and the explicit static/extreme formulae. This is
still a computer-assisted conditional proof, not a Lean kernel proof.
"""
import argparse,collections,gzip,json,os,pathlib,sqlite3,struct,sys,time
from itertools import combinations
from functools import lru_cache
from projection_bound import add,below,bits,induced,static,solved,TABLE
from rank2 import exact_extreme
from disk_oracle import normalize,degree_key
from forward_lower import same
from fast_projection import cuts,known
from symmetric_prefix_certificate import eligible_extra,cut_data
from pathlib import Path

def load(p):
 p=Path(p)
 if not p.exists():p=Path(str(p)+'.gz')
 with (gzip.open(p,'rt') if str(p).endswith('.gz') else p.open())as h:return json.load(h)
def key(P,k):
 P,k=normalize(P,k);a=degree_key(P,k)
 if k==len(P)+1-k:a=min(a,degree_key(below(P),k))
 return a

def source_file(s):
 if s.startswith('verified-prefix-case-'):
  i=int(s.rsplit('-',1)[1]);
  for suffix in ('witness.json.gz','no.json.gz','augmented.json.gz','witness.json','no.json','augmented.json'):
   p=Path(f'prefix-case-{i}-{suffix}')
   if p.exists():return str(p)
  raise FileNotFoundError(s)
 if Path(s).exists():return s
 if Path(s+'.gz').exists():return s+'.gz'
 raise FileNotFoundError(s)

def build(db,final):
 # Every source occurs in the already validated final contract index.
 files=sorted({source_file(r[3]) for r in load(final)}|{'prefix-case-0-no.json'},key=lambda p:(Path(p).stat().st_mtime,p))
 con=sqlite3.connect(db);con.execute('pragma journal_mode=OFF');con.execute('pragma synchronous=OFF');con.execute('pragma cache_size=-32768');con.execute('create table if not exists claims (key blob, poset blob, k integer, v integer, src integer, node integer)');con.execute('create table if not exists sources (id integer primary key, file text)')
 assert con.execute('select count(*) from sources').fetchone()[0]==0
 t=time.time();N=0
 for sid,p in enumerate(files):
  d=load(p);rows=[]
  for i,r in enumerate(d['nodes']):
   P,k=normalize(tuple(r['P']),r['k']);v=r['b']+1
   if v<1:continue
   rows.append((key(P,k),struct.pack('<'+'H'*len(P),*P),k,v,sid,i))
  con.executemany('insert into claims values(?,?,?,?,?,?)',rows);con.execute('insert into sources values(?,?)',(sid,p));N+=len(rows)
  if sid%15==0:print('index',sid+1,'/',len(files),'claims',N,'sec',round(time.time()-t,1),flush=True)
 con.commit();con.execute('create index claims_key on claims(key,v)');con.execute('create index claims_raw on claims(poset,k,v)');con.commit();con.close();print('index complete',N,'claims',len(files),'sources',flush=True)

class Audit:
 def __init__(self,db):
  self.con=sqlite3.connect('file:'+db+'?mode=ro',uri=True);self.con.execute('pragma cache_size=-32768');self.con.execute("attach database 'file:proof-costs.sqlite?mode=ro' as costdb");self.files=dict(self.con.execute('select * from sources'));self.memo={};self.active=set();self.checked=set();self.stack=[];self.deps=collections.defaultdict(set);self.external=set();self.chosen={};self.counts=collections.Counter();self.t=time.time();self.forward=collections.defaultdict(list)
  for f in ('forward-lower.json','forward-median15-sea.json'):
   for P,k,v,src in load(f):self.forward[key(tuple(P),k)].append((tuple(P),k,v,f))
 @lru_cache(maxsize=6)
 def dag(self,sid):return load(self.files[sid])['nodes']
 @lru_cache(maxsize=200000)
 def base(self,P,k,need):
  if need<=0:return True
  v=exact_extreme(P,k)
  if v is not None and v>=need:self.external.add(('extreme',P,k,need));return True
  v=known(P,k,True)
  if v is not None and v>=need:self.external.add(('published-corpus-or-sym',P,k,need));return True
  for Q,j,v,f in self.forward.get(key(P,k),()):
   if v>=need and same(P,k,Q,j):self.external.add((f,Q,j,need));return True
  return False
 @lru_cache(maxsize=40000)
 def candidates(self,P,k,need):
  raw=struct.pack('<'+'H'*len(P),*P)
  rows=list(self.con.execute('select p.poset,p.k,p.v,p.src,p.node from claims p join costdb.costs c on p.src=c.src and p.node=c.node where p.key=? and p.v>=? and c.skip=0 order by c.score,p.src,p.v',(key(P,k),need)))
  return tuple((q,j,v,sid,i) for q,j,v,sid,i in rows if same(P,k,struct.unpack('<'+'H'*(len(q)//2),q),j))
 def claim(self,P,k,need):
  P,k=normalize(tuple(P),k);K=(P,k,need)
  self.counts["claims"]+=1
  if self.counts["claims"]%1000==0:print("claims",self.counts["claims"],"checked",len(self.checked),"active",len(self.active),"source",self.files[self.stack[-1][0]] if self.stack else None,"sec",round(time.time()-self.t,1),flush=True)
  if K in self.memo:
   sid,i=self.memo[K]
   if self.stack:self.deps[self.stack[-1]].add((sid,i))
   return True
  if self.base(P,k,need):return True
  if static(P,k)>=need:self.external.add(('static',P,k,need));return True
  # Candidate ordering is a convenience, never trust db values alone.
  raw=struct.pack('<'+'H'*len(P),*P)
  rows=self.candidates(P,k,need)
  for q,j,v,sid,i in rows:
   I=(sid,i)
   if I in self.active:continue
   Q=struct.unpack('<'+'H'*(len(q)//2),q)  # isomorphism tested in cached candidate lookup
   # Check actual source node before accepting any claimed bound.
   r=self.dag(sid)[i];R,rk=normalize(tuple(r['P']),r['k']);assert r['b']+1>=need and same(P,k,R,rk)
   if self.node(sid,i):
    self.memo[K]=I
    if self.stack:self.deps[self.stack[-1]].add(I)
    return True
  if static(P,k)>=need:self.external.add(('static',P,k,need));return True
  return False
 def terminal(self,P,k,b,w):
  if w is True:
   if b<0 or static(P,k)>b or self.base(P,k,b+1):return True
   if self.claim(P,k,b+1):return True
   for D,U,S,k2,c in cuts(P,k,4):
    if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<=b:continue
    if self.claim(induced(P,S),k2,b+1-c):return True
   return False
  tag,*args=w
  if tag=='budget':return b<0 and not args
  if tag=='static':return static(P,k)>=args[0]>b
  if tag=='known':return args[0]>b and self.claim(P,k,b+1)
  assert tag=='projection';D,U,c,v=args;S,k2,X,Y,c0,Q=cut_data(P,D,U,k)
  return c0==c and c+v>b and self.claim(Q,k2,v)
 def tight(self,P,k,b,i,j,w):
  D,U,c,v,kind,dr,h=w;S,k2,X,Y,c0,Q=cut_data(P,D,U,k)
  if c0!=c or c+v!=b:return False
  if kind==1:return eligible_extra(i,j,D,U,S,X,Y) and self.claim(Q,k2,v)
  assert kind==0 and (1<<i|1<<j)&S==(1<<i|1<<j);ix={x:y for y,x in enumerate(bits(S))};x,y=ix[i],ix[j]
  return dr in (0,1) and h>v-1 and self.claim(add(Q,x,y)if dr==0 else add(Q,y,x),k2,v)
 def old_tight(self,P,k,b,i,j,M=3):
  for D,U,S,k2,c in cuts(P,k,M):
   v=b-c
   if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]<v:continue
   B=below(P);X=sum(1<<x for x in bits(D) if not(P[x]&~U));Y=sum(1<<x for x in bits(U) if not(B[x]&~D));m=1<<i|1<<j
   if m&S==m:
    ix={x:y for y,x in enumerate(bits(S))};Q=induced(P,S)
    if self.claim(add(Q,ix[i],ix[j]),k2,v) or self.claim(add(Q,ix[j],ix[i]),k2,v):return True
   elif eligible_extra(i,j,D,U,S,X,Y) and self.claim(induced(P,S),k2,v):return True
  return False
 def node(self,sid,i):
  I=(sid,i)
  if I in self.checked:return True
  if I in self.active:return False
  self.counts["attempts"]+=1
  if self.counts["attempts"]%100==0:print("attempts",self.counts["attempts"],"checked",len(self.checked),"active",len(self.active),"source",self.files[sid],"sec",round(time.time()-self.t,1),flush=True)
  self.active.add(I);self.stack.append(I)
  try:
   a=self.dag(sid)[i];P=tuple(a['P']);k=a['k'];b=a['b']
   if b>=0 and solved(P,k):return False
   # Require actual strict transitive poset, not arbitrary masks.
   n=len(P);full=(1<<n)-1
   if any((r&~full) or (r>>x&1) or any(P[y]&~r for y in bits(r)) for x,r in enumerate(P)):return False
   if a.get('terminal'):
    if not self.terminal(P,k,b,a['terminal']):return False
   else:
    B=below(P);pairs={(x,y)for x,y in combinations(range(n),2)if not((P[x]|B[x])>>y&1)};rows={(x,y):(d,j,w)for x,y,d,j,*w in a['rejects']}
    if len(rows)!=len(a['rejects']) or set(rows)!=pairs:return False
    # Only one exact representative per unordered twin class is needed.
    # The verified twin-pair theorem transports forbidden first moves.
    # Retain a mapping for later Lean certificate generation.
    cls=[(P[x],B[x])for x in range(n)];groups=collections.defaultdict(list)
    for (x,y),(dr,j,w) in rows.items():
     groups[tuple(sorted((cls[x],cls[y])))].append((x,y,dr,j,w))
    chosen=[]
    for rs in groups.values():
     # Prefer explicit extra cuts to tiny known subproblems; all checked.
     def score(row):
      x,y,dr,j,w=row
      if dr>=0:return (2,0,0)
      if not w:return (5,0,0)
      D,U,c,v,kind,_,_=w
      return (0 if kind==1 else 1,n-(D|U).bit_count(),v)
     chosen.append(min(rs,key=score))
    self.chosen[I]=[(x,y)for x,y,_,_,_ in chosen]
    for x,y,dr,j,w in chosen:
     if dr==-1:
      if j!=-1 or not(self.tight(P,k,b,x,y,w)if w else self.old_tight(P,k,b,x,y)):return False
     else:
      if dr not in (0,1) or not 0<=j<len(self.dag(sid)):return False
      r=self.dag(sid)[j];Q,rk=normalize(add(P,x,y)if dr==0 else add(P,y,x),k)
      if r['b']!=b-1 or not same(Q,rk,tuple(r['P']),r['k']):return False
      if not self.node(sid,j):return False
      self.deps[I].add((sid,j))
   self.checked.add(I)
   if len(self.checked)%1000==0:
    print('checked nodes',len(self.checked),'external obligations',len(self.external),'sec',round(time.time()-self.t,1),flush=True)
    json.dump({'checked_nodes':len(self.checked),'external_obligations':sorted(self.external)},open('dependency-audit-v6-partial.json','w'),separators=(',',':'))
   return True
  finally:self.stack.pop();self.active.remove(I)
 def run(self):
  sid=next(s for s,f in self.files.items()if Path(f).name=='prefix-case-0-no.json');r=self.dag(sid)[0];assert r['P']==[0]*16 and r['k']==8 and r['b']==28
  ok=self.node(sid,0);print('ROOT AUDIT',ok,'checked',len(self.checked),'external',len(self.external),'elapsed',round(time.time()-self.t,2),flush=True)
  if ok:
   # Reachable graph, not all successful experimental branches.
   seen=set();todo=[(sid,0)]
   while todo:
    I=todo.pop()
    if I in seen:continue
    seen.add(I);todo.extend(self.deps[I])
   json.dump({'root':[sid,0],'sources':self.files,'reachable_nodes':sorted(seen),'external_obligations':sorted(self.external)},open('root-dependency-audit-v6.json','w'),separators=(',',':'))
   with gzip.open('root-dependency-audit-v6-memo.json.gz','wt') as f:json.dump([[P,k,v,sid,j] for (P,k,v),(sid,j) in self.memo.items()],f,separators=(',',':'))
   with gzip.open('root-dependency-audit-v6-orbits.json.gz','wt') as f:json.dump([[sid,j,self.chosen.get((sid,j),[])] for sid,j in sorted(seen)],f,separators=(',',':'))
   print('REACHABLE',len(seen),'sources',len({i for i,j in seen}),flush=True)
  assert ok,'unable to establish all recursive dependencies; no new proof claim'
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--db',default='proof-claims.sqlite');p.add_argument('--index',default='checkpoint-round92-lower.json');p.add_argument('--build',action='store_true');a=p.parse_args()
 sys.setrecursionlimit(10000)
 if a.build:build(a.db,a.index)
 else:Audit(a.db).run()
