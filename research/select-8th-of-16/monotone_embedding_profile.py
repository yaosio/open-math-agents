"""Estimate potential from coordinating topological labels.
Do not change certificate; check alternate monotone embeddings explicitly."""
import json,gzip,collections,time
from projection_bound import bits,below,induced
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
sample={(int(r.split()[0]),int(r.split()[1])) for r in open('weighted-graph-sample.txt')}
prior={};stats=collections.Counter();wanted=collections.defaultdict(collections.Counter);t=time.monotonic()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;P=tuple(r['P']);prior[sid,i]=P
 if (sid,i)not in sample:continue
 for D,U,c,rev,f,rr,ps in r['rule'][1]:
  Q=tuple(rr[2])if rr[0]=='base'else prior[tuple(rr[1:])]
  key=tuple(rr[1:])if rr[0]=='node'else (rr[1],tuple(rr[2]),rr[3])
  S=((1<<len(P))-1)^(D|U);A=induced(P,S);A=below(A)if rev else A
  m=len(Q);order=list(range(m))
  if rev:order.reverse()
  loc={j:i for i,j in enumerate(bits(S))}
  def works(g):
   if any(not(Q[g[x]]>>g[y]&1)for x,row in enumerate(A)for y in bits(row)):return False
   return all(x not in loc or y not in loc or (Q[g[loc[x]]]>>g[loc[y]]&1)or(Q[g[loc[y]]]>>g[loc[x]]&1)for x,y in ps)
  stats['groups']+=1
  if works(order):stats['monotone already']+=1
  inv=[0]*m
  for a,b in enumerate(f):inv[b]=a
  # Desired labeling new=old position in parent compact order, reversed for the dual case.
  if rev:inv=[m-1-v for v in inv]
  if all(inv[x]<inv[y]for x,row in enumerate(Q)for y in bits(row)):
    stats['alignment eligible']+=1;wanted[key][tuple(inv)]+=1
print(stats,'distinct targets',len(wanted),'max simultaneous ignoring outgoing changes',sum(max(c.values())for c in wanted.values()),'seconds',time.monotonic()-t)
