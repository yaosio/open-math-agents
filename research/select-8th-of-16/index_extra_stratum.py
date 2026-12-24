import sqlite3,struct,json,gzip,sys,time
from known_quick import hashp,normalize
l=int(sys.argv[1]);raw,mapped,dedup=sys.argv[2:];c=sqlite3.connect('verified-strata-index.sqlite')
assert c.execute('SELECT count(*) FROM req WHERE layer=?',(l,)).fetchone()[0]==0
def rows():
 for line in open(raw):
  i,n,k,v,*P=map(int,line.split());assert len(P)==n;P,k=normalize(tuple(P),k)
  yield (l,i,len(P),k,v,struct.pack('<Q',hashp(P,k)),struct.pack('<'+'H'*len(P),*P))
def maps():
 with gzip.open(mapped,'rt')as f:
  for line in f:
   i,r,mp=json.loads(line);yield l,i,json.dumps(r,separators=(',',':'))
 if dedup!='none':
  with gzip.open(dedup,'rt')as f:
   for line in f:
    i,j,*_=json.loads(line);yield l,i,json.dumps(['target',j],separators=(',',':'))
c.executemany('INSERT INTO req VALUES(?,?,?,?,?,?,?)',rows())
c.executemany('INSERT INTO maps VALUES(?,?,?)',maps())
a=c.execute('SELECT count(*) FROM req WHERE layer=?',(l,)).fetchone()[0];b=c.execute('SELECT count(*) FROM maps WHERE layer=?',(l,)).fetchone()[0]
assert a==b
c.commit();print('INDEXED additional layer',l,a)
