import sys,json,gzip,collections
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
hits={}
for row in open(sys.argv[1]):
 a=row.split()
 if a[0]=='row':hits[tuple(map(int,a[1:3]))]=int(a[7])
 elif a[0]=='full':hits[tuple(map(int,a[1:3]))]=-1
def refs(x):
 if isinstance(x,list):
  if len(x)==3 and x[0]=='node':yield tuple(x[1:])
  else:
   for a in x:
    if isinstance(a,list):yield from refs(a)
G={};grp={};changed=0;rg=0;anchors={}
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ=='root':root=tuple(obj)
 elif typ=='node':
  sid,i,r=obj;key=sid,i;rule=r['rule'];P=tuple(r['P']);n=len(P);b=r['b'];k=r['k']
  if not any(P) and n==14:anchors[k,b]=key
  old=len(rule[1])if rule[0]=='grouped'else 0
  if key in hits:
    good=hits[key];B=below(P);twins=set((P[v],B[v])for v in bits(good))if good>=0 else set(zip(P,B));mask=sum(1<<i for i in range(n)if (P[i],B[i])in twins)
    groups=[g for g in rule[1]if not all(mask&((1<<x)|(1<<y))for x,y in g[-1])]
    if len(groups)!=old:
       changed+=1;rg+=old-len(groups);rule=['grouped',groups,rule[2]]
       G[key]=set(refs(rule))|{'anchors'}
       grp[key]=len(groups);continue
  G[key]=set(refs(rule));grp[key]=old
# root anchors used by ordinary known 14 lower bounds, independent of 15+ states
base={anchors[7,24],anchors[6,23]} if (6,23)in anchors else {anchors[7,24]}
seen=set();q=[root]
while q:
 x=q.pop()
 if x in seen:continue
 seen.add(x)
 if x=='anchors':q.extend(base)
 else:q.extend(G[x])
seen.discard('anchors')
print('anchors',base,'changed parents',changed,'direct removed groups',rg,'live',len(seen),'groups',sum(grp[x]for x in seen),'original groups',1869806,'net savings',1869806-sum(grp[x]for x in seen))
