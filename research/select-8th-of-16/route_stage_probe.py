"""Measure optional routing stages under different completions of the
same checked partial vertex map. No changes to certified graph."""
import gzip,json,collections,time,itertools
from functools import lru_cache
from projection_bound import bits
from benes_route import route,verify
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
@lru_cache(maxsize=200000)
def score(p):
 rs=route(p);verify(list(p),rs);a=sum(1<<i for i,(_,m)in enumerate(rs)if m);return (a.bit_count(),sum(m.bit_count()for _,m in rs),a)
def completions(S,f):
 p=[None]*16
 for x,y in zip(bits(S),f):p[x]=y
 X=[i for i,x in enumerate(p)if x is None];Y=[i for i in range(16)if i not in f]
 def fill(xx,yy):
  q=p[:]
  for x,y in zip(xx,yy):q[x]=y
  return tuple(q)
 original=fill(X,Y)
 common=set(X)&set(Y);p2=p[:]
 for i in common:p2[i]=i
 X2=[i for i in X if i not in common];Y2=[i for i in Y if i not in common]
 for x,y in zip(X2,Y2):p2[x]=y
 ident=tuple(p2)
 best=min((score(original),original),(score(ident),ident))
 # Limited swap search, optimizing stage count before switches.
 for i,x in enumerate(X):
  for y in X[i+1:]:
   q=list(best[1]);q[x],q[y]=q[y],q[x];q=tuple(q)
   v=score(q)
   if v<best[0]:best=(v,q)
 return score(original),score(ident),best[0]
c=collections.Counter();dist=[collections.Counter() for _ in range(3)];parents=[collections.Counter()for _ in range(3)];t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj
 if(sid,i)not in sample:continue
 n=len(r['P']);rule=r['rule'];agg=[0,0,0]
 for D,U,ch,rev,f,ref,ps in rule[1]:
  S=((1<<n)-1)^(D|U);a=completions(S,tuple(f));c['groups']+=1
  for j,sc in enumerate(a):dist[j][sc[0]]+=1;c['switches'+str(j)]+=sc[1];agg[j]|=sc[2]
 for j,a in enumerate(agg):parents[j][a.bit_count()]+=1
print('groups',c,'stage distribution',dist,'parent union stages',parents,'sec',time.monotonic()-t)
