import gzip,json,collections,time
from projection_bound import bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
ct=collections.Counter();by=collections.Counter();t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;tag,*w=r['rule'];n=len(r['P'])
 if tag!='grouped' or any(g[2]for g in w[0]):continue
 for D,U,c,rev,f,rr,ps in w[0]:
  S=((1<<n)-1)^(D|U);em=list(bits(S));cnt=len(f)
  ct['groups']+=1
  ct['identity']+=all(a==b for a,b in zip(em,f))
  ct['monotone']+=f==list(range(cnt))
  ct['single_swap_relative']+=sum(a!=b for a,b in zip(range(cnt),f))<=2
  ct['few_moved_relative']+=sum(a!=b for a,b in zip(range(cnt),f))<=4
  ct['same_n']+=cnt==n
  ct['one_deleted']+=cnt==n-1
  ct['two_deleted']+=cnt==n-2
  by[cnt,n]+=1
print(ct,'sizes',by.most_common(15),'sec',time.monotonic()-t)
