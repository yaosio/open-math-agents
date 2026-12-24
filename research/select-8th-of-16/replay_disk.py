"""Resume independently checked chronological source ledger without
retaining hundreds of thousands of posets in RAM. Source hashes checked
against the prior completed ledger before reuse. All newly imported
facts are available only after full checker success."""
import json,sqlite3,time,pathlib,hashlib,struct,sys,os
from functools import lru_cache
import replay_verified_chain as R
from disk_oracle import degree_key,normalize
from forward_lower import same
from projection_bound import below,static
import verify_no as V
import max_deletion_constraints as M
from fast_projection import known
db=sqlite3.connect('file:proof-claims.sqlite?mode=ro',uri=True)
db.execute('pragma cache_size=-32768')
files=dict(db.execute('select id,file from sources order by id'))
ids={v:k for k,v in files.items()}
db.execute('create temp table verified(src integer primary key)')
ledger=json.load(open('root-replay-ledger.json'))
for e in ledger:
 p=e['file'];assert p in ids and hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()==e['sha256']
 db.execute('insert into verified values (?)',(ids[p],))
base=M.lb
@lru_cache(maxsize=100000)
def disk_lb(P,k):
 P,k=normalize(P,k);v=base(P,k);keys=[degree_key(P,k)]
 if k==len(P)+1-k:keys.append(degree_key(below(P),k))
 for key in keys:
  # no values from unverified source files
  for raw,j,w in db.execute('select p.poset,p.k,p.v from claims p join verified v on p.src=v.src where p.key=? and p.v>? order by p.v desc',(key,v)):
   Q=struct.unpack('<'+'H'*(len(raw)//2),raw)
   if w>v and same(P,k,Q,j):v=w;break
 return v
V.lb=disk_lb
start=time.time();N=sum(e['nodes']for e in ledger);done={e['file']for e in ledger}
pending=[p for p in files.values()if p not in done]
print('RESUME verified',len(ledger),'sources',N,'nodes; pending',len(pending),flush=True)
while pending:
 again=[];progress=0
 for p in pending:
  d=R.load(p)
  try:n=R.check(d)
  except (AssertionError,KeyError,IndexError,ValueError)as e:
   again.append(p);print('postpone',p,str(e)[:160],flush=True);continue
  db.execute('insert into verified values (?)',(ids[p],))
  disk_lb.cache_clear();V.bound.cache_clear();V.checked_cut.cache_clear();M.lb.cache_clear();static.cache_clear();below.cache_clear()
  N+=n;progress+=1
  ledger.append({'file':p,'sha256':hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest(),'nodes':n})
  print('verified',len(ledger),'sources',N,'nodes',p,'sec',round(time.time()-start,2),flush=True)
  tmp='root-replay-ledger.tmp.json'
  json.dump(ledger,open(tmp,'w'),indent=2);os.replace(tmp,'root-replay-ledger.json')
  if pathlib.Path(p).name=='prefix-case-0-no.json':
   r=d['nodes'][d['root']];assert r['P']==[0]*16 and r['k']==8 and r['b']==28
   print('FULL ROOT REPLAY VERIFIED',N,'nodes',len(ledger),'sources; published base assumptions remain',flush=True);sys.exit(0)
 if not progress:raise RuntimeError('replay stalled: '+str(again))
 pending=again
raise RuntimeError('root not in replay')
