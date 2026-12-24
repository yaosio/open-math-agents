"""Generate checkable restricted-opening rejection witness.
Leaves use previously published exact corpus values or static bound.
This is not a global proof for 16 elements and not a Lean certificate.
"""
import json,time,gzip
from functools import lru_cache
from projection_bound import add,below,reduce,solved
from runnerup_guard import guard,runner
nodes=[]
ids={}
def cert(P,k,b,d):
 P,k=reduce(P,k);key=(P,k,b,d)
 if key in ids:return ids[key]
 if solved(P,k):return None
 if b<=0:
  N={'P':P,'k':k,'b':b,'leaf':['unsolved_zero']}
 else:
  ok,w=guard(P,k,b,4)
  if ok:N={'P':P,'k':k,'b':b,'leaf':w}
  else:
   if d<=0:return None
   B=below(P);out=[]
   for x in range(len(P)):
    for y in range(x+1,len(P)):
     if (P[x]|B[x])>>y&1:continue
     A=cert(add(P,x,y),k,b-1,0)
     if A is not None:out.append((x,y,0,A));continue
     Z=cert(add(P,y,x),k,b-1,0)
     if Z is not None:out.append((x,y,1,Z));continue
     if d>1:
      A=cert(add(P,x,y),k,b-1,d-1)
      if A is not None:out.append((x,y,0,A));continue
      Z=cert(add(P,y,x),k,b-1,d-1)
      if Z is not None:out.append((x,y,1,Z));continue
     return None
   N={'P':P,'k':k,'b':b,'children':out}
 i=len(nodes);nodes.append(N);ids[key]=i;return i
if __name__=='__main__':
 t=time.time();root=cert(runner(False),8,13,2)
 if root is None:raise SystemExit('No certificate')
 # Exclude nodes from failed alternatives, keeping only reachable dag.
 seen=set();todo=[root]
 for i in todo:
  if i in seen:continue
  seen.add(i)
  todo.extend(c[3] for c in nodes[i].get('children',[]))
 order=sorted(seen);mp={i:j for j,i in enumerate(order)}
 out=[]
 for i in order:
  N=nodes[i].copy()
  if 'children' in N:N['children']=[(x,y,z,mp[c]) for x,y,z,c in N['children']]
  out.append(N)
 with gzip.open('runnerup-rejection-certificate.json.gz','wt') as f:json.dump({'root':mp[root],'nodes':out,'prior':'Cremer exact corpus; DOI 10.48550/arXiv.2610.18740'},f,separators=(',',':'))
 print('certificate nodes',len(out),'seconds',round(time.time()-t,2),'root',mp[root])
