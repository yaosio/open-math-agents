"""Focused backwards upper propagation from verified certificate states.
Remove a Hasse cover, take remaining transitive closure. One child is
known, so if the opposite child has a certified upper, predecessor
gets max(children)+1. No claim on any unsolved state.
"""
import json,collections,time
from projection_bound import below,bits,add,reduce,TABLE
from disk_oracle import Oracle,degree_key,iso,normalize
from rank2 import exact_extreme
from probe_runnerup import runner

O=Oracle('corpus.sqlite')
class U:
 def __init__(self):
  self.buckets=collections.defaultdict(list);self.rows=[];self.improvements=[]
 def insert(self,P,k,v,source):
  P,k=normalize(P,k);key=degree_key(P,k)
  for row in self.buckets[key]:
   if iso(P,row[0]):
    if v<row[2]:
     row[2]=v;row[3]=source;self.improvements.append(row);return True
    return False
  row=[P,k,v,source];self.buckets[key].append(row);self.rows.append(row);self.improvements.append(row);return True
 def get(self,P,k):
  P,k=normalize(P,k);n=len(P)
  v=exact_extreme(P,k)
  if v is not None:return v,('Floyd',)
  if n<=12:
   v=O.get(P,k)
   if v is not None:return v,('published exact',P,k)
  best=None;src=None
  for row in self.buckets.get(degree_key(P,k),()):
   if iso(P,row[0]) and (best is None or row[2]<best):
    best=row[2];src=('contract',row[0],row[1],row[2])
  if k==n+1-k:
   Q=below(P)
   for row in self.buckets.get(degree_key(Q,k),()):
    if iso(Q,row[0]) and (best is None or row[2]<best):
     best=row[2];src=('dual contract',row[0],row[1],row[2])
  return best,src

def cover_edges(P):
 B=below(P)
 for i in range(len(P)):
  for j in bits(P[i]):
   if not(P[i]&B[j]):yield i,j
def remove_cover(P,i,j):
 A=[0]*len(P)
 for x,y in cover_edges(P):
  if (x,y)!=(i,j):A[x]|=1<<y
 # Warshall closure
 for v in range(len(P)):
  for x in range(len(P)):
   if A[x]>>v&1:A[x]|=A[v]
 A=tuple(A);assert add(A,i,j)==P
 return A
if __name__=='__main__':
 U0=U()
 for file,name,P,k,v in json.load(open('upper-oracle.json')):U0.insert(tuple(P),k,v,('published',file,name))
 U0.improvements.clear()
 print('initial unique',len(U0.rows),flush=True);t=time.time()
 quarter=(0,)*16
 for w in range(0,16,4):quarter=add(add(add(quarter,w,w+1),w+2,w+3),w,w+2)
 for step in range(5):
  count=0
  snapshot=list(U0.rows)
  for row in snapshot:
   P,k,v,source=row
   for i,j in cover_edges(P):
    R=remove_cover(P,i,j)
    # Must preserve the original rank, even if R is subsequently reduced.
    S=add(R,j,i);u,src=U0.get(S,k)
    if u is None:continue
    if U0.insert(R,k,max(v,u)+1,('compare',P,k,v,i,j,S,u,src)):
     count+=1
   if len(U0.rows)>=20000:break
  print('round',step+1,'added/improved',count,'total',len(U0.rows),'quarter upper',U0.get(quarter,8)[0],'seconds',round(time.time()-t,2),flush=True)
  if count==0 or len(U0.rows)>=20000:break
 json.dump(U0.rows,open('backward-upper.json','w'))
