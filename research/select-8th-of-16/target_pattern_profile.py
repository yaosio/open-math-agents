import json,gzip,collections
from projection_bound import below
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
prior={};stats=collections.Counter()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;prior[sid,i]=tuple(r['P'])
 if (sid,i)not in sample:continue
 for D,U,c,rev,f,rr,ps in r['rule'][1]:
    Q=tuple(rr[2])if rr[0]=='base'else prior[tuple(rr[1:])]
    B=below(Q);rows=len(set(Q)-{0});cols=len(set(B)-{0});twins=len(set(zip(Q,B)));e=sum(x.bit_count()for x in Q)
    stats['groups']+=1;stats['rowDistinct',rows]+=1;stats['minRowCol',min(rows,cols)]+=1;stats['twins',twins]+=1;stats['size',len(Q)]+=1;stats['edges',e]+=1
print('groups',stats['groups'])
for key in ['rowDistinct','minRowCol','twins','size','edges']:
 print(key,sorted((n,c)for (k,n),c in [(a,b)for a,b in stats.items()if isinstance(a,tuple)]if k==key))
