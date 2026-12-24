import sqlite3,json,time
from pathlib import Path
t=time.monotonic();c=sqlite3.connect('native-strata-nodes.sqlite')
c.executescript('PRAGMA journal_mode=OFF;PRAGMA synchronous=OFF;DROP TABLE IF EXISTS sources;DROP TABLE IF EXISTS nodes;CREATE TABLE sources(id INTEGER PRIMARY KEY,file TEXT UNIQUE);CREATE TABLE nodes(sid INTEGER,idx INTEGER,data TEXT,PRIMARY KEY(sid,idx)) WITHOUT ROWID;')
files=[]
for p in ['root-layer2-all-sources.txt','root-second-old-sources.txt','root-second-correction-sources.txt','root-layer4-third-sources.txt','root-layer5-fourth-sources.txt','root-provenance-sources.txt','root-sixth-sources.txt']:
 files.extend(Path(p).read_text().splitlines())
N=0
for sid,f in enumerate(files):
 d=json.load(open(f));c.execute('INSERT INTO sources VALUES(?,?)',(sid,f))
 c.executemany('INSERT INTO nodes VALUES(?,?,?)',((sid,i,json.dumps(r,separators=(',',':')))for i,r in enumerate(d['nodes'])))
 N+=len(d['nodes'])
 if sid%30==0:print(sid,N,round(time.monotonic()-t,1),flush=True)
c.commit();print('INDEXED',len(files),N,round(time.monotonic()-t,1),flush=True)
