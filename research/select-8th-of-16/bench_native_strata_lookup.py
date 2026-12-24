import sqlite3,json,time,random
from functools import lru_cache
c=sqlite3.connect('file:native-strata-nodes.sqlite?mode=ro',uri=True)
files=dict(c.execute('select id,file from sources'));counts=dict(c.execute('select sid,count(*) from nodes group by sid'))
rng=random.Random(16);refs=[(i,rng.randrange(counts[i]))for i in rng.choices(list(counts),weights=list(counts.values()),k=1000)]
@lru_cache(maxsize=16)
def old(i):return json.load(open(files[i]))['nodes']
t=time.monotonic();x=[old(i)[j]for i,j in refs];a=time.monotonic()-t
t=time.monotonic();y=[json.loads(c.execute('select data from nodes where sid=? and idx=?',(i,j)).fetchone()[0])for i,j in refs];b=time.monotonic()-t
assert x==y
print('verified',len(refs),'exact node reads, old',a,'sec, DB',b,'sec, ratio',a/b,old.cache_info())
