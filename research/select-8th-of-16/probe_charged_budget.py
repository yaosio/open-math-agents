import collections,time,json,gzip
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
prior={};counts=collections.Counter()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;prior[sid,i]=r['b'];rule=r['rule']
 if rule[0]!='grouped' or not any(g[2]for g in rule[1]):continue
 for D,U,c,rev,f,rr,ps in rule[1]:
  qb=prior[tuple(rr[1:])]if rr[0]=='node'else rr[-1]-1
  counts['groups']+=1;counts['c_gt_b']+=c>r['b'];counts['over31']+=qb+c+2>31;counts['max_budget_sum']=max(counts['max_budget_sum'],qb+c+2)
print(counts)
