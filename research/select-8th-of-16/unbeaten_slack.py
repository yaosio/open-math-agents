"""Gemini-suggested max-candidate slack analysis, using full (unreduced)
16-key symmetric opening histories. Every known bound is independently
verified earlier; missing lower values are unknown, not soft evidence.
A surviving unbeaten x with d comparisons requires
  (t-d)+V8(Q_x) <= 28-d-[d=0].
In particular d>=2 and a projection lower reaching 27-(t-d)
refutes the original budget.
"""
import json,collections
from projection_bound import add,induced,TABLE,below
from max_deletion_constraints import lb

def slack_table():
 rows=[]
 for a in range(9): # forced maxima
  for b in range(8): # forced minima
   n=16-a-b;k=8-b
   if not 1<=k<=n or n==16:continue
   s=28-a-b-TABLE[n][min(k,n+1-k)-1]
   rows.append((a,b,s))
 return rows

if __name__=='__main__':
 print('tight empty-poset cut counts (max,min,slack)',[r for r in slack_table() if r[2]==0])
 print('single min/double cuts',[(a,b,s) for a,b,s in slack_table() if a+b<=2])
 ctr=collections.defaultdict(collections.Counter);examples=[]
 for P,t,path in json.load(open('symmetric-16.json')):
  P=tuple(P);d=[0]*16
  for x,y in path:d[x]+=1;d[y]+=1
  A=[x for x in range(16) if not P[x]]
  tight=[];over=[];protected=[]
  for x in A:
   Q=induced(P,((1<<16)-1)^(1<<x));v=lb(Q,8)
   if v<0:continue
   score=t-d[x]+v
   if v+int(d[x]==0)>28-t:over.append((x,d[x],v,score))
   elif v+int(d[x]==0)==28-t:tight.append((x,d[x],v,score))
   if score>=27:protected.append((x,d[x],v,score))
  c=ctr[t];c['states']+=1;c['over-bound']+=bool(over);c['tight']+=bool(tight)
  c['protected']+=bool(protected);c['protected degree>=2']+=any(y[1]>=2 for y in protected)
  if over and len(examples)<10:examples.append((t,path,over,tight))
 for t,c in sorted(ctr.items()):print(t,dict(c))
 print('examples',examples)
