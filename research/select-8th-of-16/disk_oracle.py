"""Disk-backed exact-subproblem oracle from Cremer's published corpus.
Coarse invariant index only narrows candidates; a full isomorphism
check establishes identity. No trust in hash collisions. Uses SQLite
with bounded cache, not a huge in-memory canonical-state table.
"""
import sqlite3,lzma,struct,time,sys,os
from functools import lru_cache
from projection_bound import below,reduce,solved
NO_COLOR_CACHE=bool(os.environ.get("SELECTION_NO_COLOR_CACHE"))
NO_NORMAL_CACHE=not bool(os.environ.get("SELECTION_NORMAL_CACHE")) or bool(os.environ.get("SELECTION_NO_NORMAL_CACHE"))

def dual(P):return below(P)
def _normalize(P,k):
 P,k=reduce(P,k)
 if k>len(P)+1-k:P,k=dual(P),len(P)+1-k
 return P,k
cached_normalize=lru_cache(maxsize=150000)(_normalize)
def normalize(P,k):return _normalize(tuple(P),k) if NO_NORMAL_CACHE else cached_normalize(tuple(P),k)
def _degree_key(P,k):
 B=below(P);return bytes([len(P),k]+sorted((P[i].bit_count()<<4)|B[i].bit_count() for i in range(len(P))))
cached_degree_key=lru_cache(maxsize=150000)(_degree_key)
def degree_key(P,k):return _degree_key(tuple(P),k) if NO_COLOR_CACHE else cached_degree_key(tuple(P),k)
def canonical_bucket(P,k):
 P,k=normalize(P,k)
 a=degree_key(P,k)
 if k==len(P)+1-k:
  Q=dual(P);b=degree_key(Q,k)
  if b<a:return b,Q,k
 return a,P,k

# Explicit graph-isomorphism test; identical degree signatures are
# NOT taken as proof of isomorphism.
def _colors(P):
 B=below(P);n=len(P)
 def label(s):
  d={h:i for i,h in enumerate(sorted(set(s)))}
  return tuple(d[h] for h in s)
 c=label([(P[x].bit_count(),B[x].bit_count()) for x in range(n)])
 from projection_bound import bits
 for _ in range(n):
  s=[(c[x],tuple(sorted(c[y] for y in bits(P[x]))),tuple(sorted(c[y] for y in bits(B[x])))) for x in range(n)]
  c2=label(s)
  if c2==c:break
  c=c2
 sig=tuple(sorted((c[x],P[x].bit_count(),B[x].bit_count(),tuple(sorted(c[y] for y in bits(P[x]))),tuple(sorted(c[y] for y in bits(B[x])))) for x in range(n)))
 return c,sig
cached_colors=lru_cache(maxsize=60000)(_colors)
def colors(P):return _colors(tuple(P)) if NO_COLOR_CACHE else cached_colors(tuple(P))
def iso(P,Q):
 if P==Q:return True
 c,s=colors(P);d,t=colors(Q)
 if s!=t:return False
 n=len(P);cand=[[j for j in range(n) if d[j]==c[i]] for i in range(n)]
 B=below(P);order=sorted(range(n),key=lambda i:(len(cand[i]),-((P[i]|B[i]).bit_count())))
 M={}
 def rec(k,used):
  if k==n:return True
  i=order[k]
  for j in cand[i]:
   if used>>j&1:continue
   if any(bool(P[i]>>x&1)!=bool(Q[j]>>y&1) or bool(P[x]>>i&1)!=bool(Q[y]>>j&1) for x,y in M.items()):continue
   M[i]=j
   if rec(k+1,used|1<<j):return True
   del M[i]
  return False
 return rec(0,0)
def build(path,db):
 con=sqlite3.connect(db)
 con.execute('pragma journal_mode=OFF');con.execute('pragma synchronous=OFF');con.execute('pragma cache_size=-32768')
 con.execute('create table if not exists states (key blob, poset blob, opt integer)')
 if con.execute('select count(*) from states').fetchone()[0]:raise RuntimeError('database already populated; do not silently overwrite')
 t=time.time();batch=[];nrows=0
 # No canonical re-solve: archive rows already reduced, rank normalized.
 # For middle rank with equal bucket under dual, include direct and reverse
 # matching in queries, not a duplicate database entry.
 with lzma.open(path,'rt') as f:
  for line in f:
   n,k,v,ss,_,__,kind,*_=line.rstrip().split('\t');n,k,v=map(int,(n,k,v))
   if kind!='exact':continue
   P=tuple(int(s,16) for s in ss.split(','))
   key,Q,k=canonical_bucket(P,k)
   batch.append((key,struct.pack('<'+'H'*n,*Q),v));nrows+=1
   if len(batch)>=10000:
    con.executemany('insert into states values(?,?,?)',batch);batch=[]
    if nrows%100000==0:print('indexed',nrows,round(time.time()-t,1),flush=True)
 if batch:con.executemany('insert into states values(?,?,?)',batch)
 con.commit();con.execute('create index state_key on states(key)');con.commit()
 print('complete',nrows,round(time.time()-t,1),flush=True)
 con.close()

class Oracle:
 def __init__(self,db):
  self.con=sqlite3.connect('file:'+db+'?mode=ro',uri=True)
  self.con.execute('pragma cache_size=-32768')
 @lru_cache(maxsize=100000)
 def get(self,P,k):
  key,P,k=canonical_bucket(P,k);n=len(P)
  if solved(P,k):return 0
  fmt='<'+n*'H'
  for b,v in self.con.execute('select poset,opt from states where key=?',(key,)):
   Q=struct.unpack(fmt,b)
   if iso(P,Q) or (k==n+1-k and iso(dual(P),Q)):return v
  return None
if __name__=='__main__':build(sys.argv[1],sys.argv[2])
