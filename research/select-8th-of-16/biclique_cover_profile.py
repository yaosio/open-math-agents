"""Exact row/column rectangle cover candidates and greedy maximal biclique
compression, verified against every source target relation."""
import json,gzip,collections,time
from functools import lru_cache
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
def rect_word(A,B):return sum(B<<(16*i)for i in bits(A))
@lru_cache(maxsize=150000)
def cover(Q):
 n=len(Q);W=sum(x<<(16*i)for i,x in enumerate(Q))
 if not W:return ()
 Bs=set(Q)-{0}
 for r in list(Bs):
    Bs|={r&x for x in list(Bs) if r&x}
 cand=[]
 for B in Bs:
    A=sum(1<<i for i,r in enumerate(Q)if r&B==B)
    E=rect_word(A,B);assert E&W==E
    cand.append((E,A,B))
 R=W;out=[]
 while R:
    E,A,B=max(cand,key=lambda row:(row[0]&R).bit_count())
    assert E&R
    out.append((A,B));R&=~E
 # Row/column grouping is a robust fallback if greedy cover worse.
 d=collections.defaultdict(int)
 for i,r in enumerate(Q):
    if r:d[r]|=1<<i
 row=list((A,B)for B,A in d.items())
 d.clear()
 for i,c in enumerate(below(Q)):
    if c:d[c]|=1<<i
 col=list((A,B)for A,B in d.items())
 out=min([out,row,col],key=len)
 z=0
 for A,B in out:z|=rect_word(A,B)
 assert z==W
 return tuple(out)
prior={};stats=collections.Counter();parent_max=collections.Counter();t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;prior[sid,i]=tuple(r['P'])
 if(sid,i)not in sample:continue
 mx=0
 for D,U,c,rev,f,rr,ps in r['rule'][1]:
    Q=tuple(rr[2])if rr[0]=='base'else prior[tuple(rr[1:])]
    R=cover(Q);stats[len(R)]+=1;mx=max(mx,len(R))
 parent_max[mx]+=1
print('group rectangle counts',sorted(stats.items()),'parent max',sorted(parent_max.items()),'cache',cover.cache_info(),'sec',time.monotonic()-t)
