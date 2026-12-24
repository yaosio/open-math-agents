"""Build a restartable random-access index of already replayed proof
nodes. This changes lookup cost, not certificate validity."""
import sqlite3,json,gzip,zlib,hashlib,time
from pathlib import Path
src=sqlite3.connect('file:proof-claims.sqlite?mode=ro',uri=True)
db=sqlite3.connect('proof-node-data.sqlite')
db.execute('pragma journal_mode=wal');db.execute('pragma synchronous=normal');db.execute('pragma cache_size=-16384')
db.execute('create table if not exists nodes(src integer,node integer,data blob,primary key(src,node)) without rowid')
db.execute('create table if not exists completed(src integer primary key,count integer,sha256 text)')
L={e['file']:e for e in json.load(open('root-replay-ledger.json'))}
t=time.monotonic();total=0
for sid,f in src.execute('select id,file from sources'):
 if db.execute('select 1 from completed where src=?',(sid,)).fetchone():continue
 h=hashlib.sha256(Path(f).read_bytes()).hexdigest()
 assert h==L[f]['sha256'],(f,h,L[f])
 with (gzip.open(f,'rt') if f.endswith('.gz') else open(f)) as stream:d=json.load(stream)
 rows=d['nodes'];db.execute('begin')
 db.executemany('insert into nodes values(?,?,?)',((sid,i,zlib.compress(json.dumps(r,separators=(',',':')).encode(),1))for i,r in enumerate(rows)))
 db.execute('insert into completed values(?,?,?)',(sid,len(rows),h));db.commit();total+=len(rows)
 if sid%10==0:print(sid,total,'nodes',round(time.monotonic()-t,1),'sec',flush=True)
 del rows,d
db.execute('pragma wal_checkpoint(truncate)')
print('INDEXED',db.execute('select sum(count),count(*) from completed').fetchone(),time.monotonic()-t,flush=True)
