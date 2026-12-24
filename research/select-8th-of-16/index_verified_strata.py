"""Disk-backed exact contract index for assembling an unconditional DAG.
All mapped rows were checked independently; lookup does not imply
correctness of unproved lower sources, which are resolved recursively."""
import sqlite3,struct,json,gzip,time
from known_quick import hashp,normalize
from pathlib import Path
t=time.monotonic()
c=sqlite3.connect('verified-strata-index.sqlite')
c.executescript('PRAGMA journal_mode=OFF; PRAGMA synchronous=OFF; DROP TABLE IF EXISTS req; DROP TABLE IF EXISTS maps; CREATE TABLE req(layer INTEGER,id INTEGER,n INTEGER,k INTEGER,v INTEGER,h BLOB,P BLOB,PRIMARY KEY(layer,id)) WITHOUT ROWID; CREATE TABLE maps(layer INTEGER,id INTEGER,payload TEXT,PRIMARY KEY(layer,id)) WITHOUT ROWID;')
S={2:('root-layer2-combined.raw','root-layer2-remaining.txt.maps.jsonl.gz.verified.gz','root-layer2-fixed-dedup-maps.jsonl.gz'),3:('root-layer3-combined.raw','root-layer3-remaining.txt.maps.jsonl.gz.verified.gz','root-layer3-dedup-maps.jsonl.gz'),4:('root-layer4.raw','root-layer4-remaining.txt.maps.jsonl.gz.verified.gz','root-layer4-dedup-maps.jsonl.gz'),5:('root-layer5.raw','root-layer5-remaining.txt.maps.jsonl.gz.verified.gz',None)}
for l,(raw,mapped,dedup)in S.items():
 def rows():
  for line in open(raw):
   i,n,k,v,*P=map(int,line.split());assert len(P)==n;P,k=normalize(tuple(P),k)
   yield (l,i,len(P),k,v,struct.pack('<Q',hashp(P,k)),struct.pack('<'+'H'*len(P),*P))
 c.executemany('INSERT INTO req VALUES(?,?,?,?,?,?,?)',rows())
 def maps():
  with gzip.open(mapped,'rt')as f:
   for line in f:
    i,r,mp=json.loads(line);yield l,i,json.dumps(r,separators=(',',':'))
  if dedup:
   with gzip.open(dedup,'rt')as f:
    for line in f:
     i,j,*_=json.loads(line);yield l,i,json.dumps(['target',j],separators=(',',':'))
 c.executemany('INSERT INTO maps VALUES(?,?,?)',maps())
 c.commit()
 a=c.execute('SELECT count(*) FROM req WHERE layer=?',(l,)).fetchone()[0]
 b=c.execute('SELECT count(*) FROM maps WHERE layer=?',(l,)).fetchone()[0]
 assert a==b,(l,a,b)
 print('indexed layer',l,a,'sec',round(time.monotonic()-t,1),flush=True)
c.execute('CREATE INDEX req_lookup ON req(layer,n,k,h,v)')
c.commit();print('index ready',round(time.monotonic()-t,1),flush=True)
