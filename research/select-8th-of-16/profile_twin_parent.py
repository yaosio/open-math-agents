import sys,json,gzip,time,collections
from projection_bound import below
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
cnt=collections.Counter();gr=collections.Counter();mt=collections.Counter();t=time.monotonic()
for mode,obj in stream_items('root-topological-weighted.json.gz'):
    if mode!='node':continue
    sid,i,r=obj
    if r['rule'][0]!='grouped':continue
    P=tuple(r['P']);B=below(P);n=len(P);d=collections.Counter(zip(P,B));m=sum(v-1 for v in d.values());q=len(r['rule'][1])
    cnt[m]+=1;gr[m]+=q;mt[n,m==0]+=1
print('parents',sum(cnt.values()),'groups',sum(gr.values()),'twin-excess histogram',sorted(cnt.items()),'groups',sorted(gr.items()),'by n',sorted(mt.items()),'seconds',time.monotonic()-t)
