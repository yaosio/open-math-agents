"""Count recurring cut/route geometries independent of budget and rank.
No claims of new lower bounds; identifies proof-check reuse opportunities."""
import gzip,json,collections,hashlib,time
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
prior={};geo=set();geoParent=set();byParent=set();pp=set();qq=set();ct=collections.Counter();t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;P=tuple(r['P']);rule=r['rule'];prior[sid,i]=P
 if rule[0]!='grouped' or any(g[2]for g in rule[1]):continue
 # exact tuples, no probabilistic hash credits
 for D,U,c,rev,f,rr,ps in rule[1]:
  Q=prior[tuple(rr[1:])]if rr[0]=='node'else tuple(rr[2])
  geo.add((P,Q,D,U,bool(rev),tuple(f)))
  geoParent.add((P,D,U))
  qq.add(Q);ct['groups']+=1
 pp.add(P);ct['parents']+=1
 if ct['parents']%20000==0:print(ct,'geo',len(geo),'cuts',len(geoParent),'P',len(pp),'Q',len(qq),'sec',round(time.monotonic()-t,1),flush=True)
print('FINAL',ct,'geo',len(geo),'cuts',len(geoParent),'P',len(pp),'Q',len(qq),'sec',time.monotonic()-t,flush=True)
