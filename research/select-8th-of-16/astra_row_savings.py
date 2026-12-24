import gzip,json,collections,sys
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
hits={};full=set()
for row in open(sys.argv[1]if len(sys.argv)>1 else' astra-opening-sample.log'.strip()):
 a=row.split()
 if a[0]=='full':full.add(tuple(map(int,a[1:3])))
 elif a[0]=='row':hits[tuple(map(int,a[1:3]))]=int(a[7])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
stats=collections.Counter();by=collections.defaultdict(collections.Counter);newfull=set()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;key=sid,i
 if key not in sample:continue
 P=tuple(r['P']);n=len(P);b=r['b'];g=r['rule'][1];B=below(P)
 stats['parents']+=1;stats['groups']+=len(g);by[n,b]['groups']+=len(g)
 if key in full:
    stats['full parents']+=1;stats['removed groups']+=len(g);by[n,b]['saved']+=len(g);newfull.add(key);continue
 good=hits.get(key,0)
 if not good:continue
 twins=set((P[v],B[v])for v in bits(good))
 expanded=sum(1<<i for i in range(n)if (P[i],B[i])in twins)
 removed=0;queries=0;tot=0
 for D,U,c,rev,f,rr,ps in g:
    queries+=sum(bool(expanded&((1<<x)|(1<<y)))for x,y in ps);tot+=len(ps)
    if all(expanded&((1<<x)|(1<<y))for x,y in ps):removed+=1
 stats['row parents']+=1;stats['removed groups']+=removed;stats['row queries removed']+=queries;stats['row queries total']+=tot
 by[n,b]['saved']+=removed
 if removed==len(g):stats['full via rows']+=1;newfull.add(key)
print(stats)
print('largest strata savings',sorted(((k,v['saved'],v['groups'])for k,v in by.items()),key=lambda a:-a[1])[:20])
json.dump([[n,b,dict(v)]for(n,b),v in by.items()],open('astra-row-stats.json','w'))
json.dump(list(map(list,newfull)),open('astra-full-rows.json','w'))
