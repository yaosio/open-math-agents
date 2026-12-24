import gzip,json,collections,time
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
by=collections.Counter();nb=collections.Counter()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 r=obj[2];tag=r['rule'][0];n=len(r['P']);b=r['b'];nb[n,b,tag]+=1
 if tag=='grouped':by[n,b]+=len(r['rule'][1])
print('group count by budget:',sorted(collections.Counter({b:sum(v for (n,c),v in by.items()if c==b)for _,b in by}).items()))
print('largest size/budget buckets:',by.most_common(25))
