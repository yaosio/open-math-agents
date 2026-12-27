# Independent replay: Python arbitrary-size integer arithmetic only, no LP,
# eigensolver or NumPy. Verifies simple, adaptive and integer-branch certificates.
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys

def parse(l):
 n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:]for i in range(5,-1,-1)];adj=[set()for _ in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if bits[k]:adj[i].add(j);adj[j].add(i)
   k+=1
 return n,adj

def data(l):
 n,adj=parse(l);edges=[(i,j)for i in range(n)for j in adj[i]if i<j];allowed=[(i,j)for i,j in combinations(range(n),2)if j not in adj[i] and not(adj[i]&adj[j])];return n,edges,allowed

def scores(l,coef,U,thresholds=None):
 n,edges,allowed=data(l);assert len(coef)==len(U)and any(coef)and all(isinstance(c,int)and c>=0 for c in coef)
 neg=0;gains=[0]*len(allowed);thresholds=thresholds or [0]*len(U);assert len(thresholds)==len(U)
 for c,u,t in zip(coef,U,thresholds):
  if not c:continue
  assert len(u)==n and all(isinstance(x,int)for x in u)
  if t:
   assert t==21*10**12 and all(x%1000000==0 for x in u)and sum(x//1000000 for x in u)%2
  v=20*sum(x*x for x in u)+sum(u)**2-24*sum(u[i]*u[j]for i,j in edges)-t;neg-=c*v
  for k,(i,j) in enumerate(allowed):gains[k]-=8*c*u[i]*u[j]
 return neg,gains

def gainmax(gains,budget,lo,hi):
 assert len(gains)==len(lo)==len(hi) and all(0<=a<=b<=2 for a,b in zip(lo,hi));rest=budget-sum(lo)
 if rest<0:return None
 val=sum(g*a for g,a in zip(gains,lo))
 for j in sorted(range(len(gains)),key=lambda j:gains[j],reverse=True):
  if gains[j]<=0 or rest<=0:break
  q=min(rest,hi[j]-lo[j]);val+=gains[j]*q;rest-=q
 return val

def simple(graphs,certfile,budget,adaptive=False):
 ids=set();margin=None
 for row in json.loads(Path(certfile).read_text()):
  if len(row)==4:i,c,U,reported=row;thresholds=None
  else:i,c,U,thresholds,reported=row
  assert 0<=i<len(graphs)and i not in ids;ids.add(i);neg,gains=scores(graphs[i],c,U,thresholds)
  gain=gainmax(gains,budget,[0]*len(gains),[2]*len(gains)) if adaptive else budget*max(0,max(gains));m=neg-gain;assert m==reported and m>0;margin=m if margin is None else min(margin,m)
 print(Path(certfile).name,'verified',len(ids),'minMargin',margin);return ids

def cover_boxes(boxes,lo,hi):
 # Reconstruct exact recursive split tree from rectangles; every leaf must cover
 # its entire rectangle. Used for the 21-leaf proof with no budget-only leaves.
 if len(boxes)==1:return boxes[0][0]==lo and boxes[0][1]==hi
 if not boxes:return False
 for j in range(len(lo)):
  for s in range(lo[j],hi[j]):
   L=[x for x in boxes if x[1][j]<=s];R=[x for x in boxes if x[0][j]>s]
   if len(L)+len(R)!=len(boxes)or not L or not R:continue
   hl=hi.copy();hl[j]=s;lr=lo.copy();lr[j]=s+1
   if cover_boxes(L,lo,hl)and cover_boxes(R,lr,hi):return True
 return False

def branch(graphs,idx,certfile,budget):
 x=json.loads(Path(certfile).read_text());assert x['result']=='closed';U=x['vectors'];ts=x.get('thresholds',[0]*len(U));boxes=[];minmargin=None
 for lo,hi,coef,m in x['certs']:
  ids=[i for i,c in coef];co=[c for i,c in coef];neg,gains=scores(graphs[idx],co,[U[i]for i in ids],[ts[i]for i in ids]);gain=gainmax(gains,budget,lo,hi);assert gain is not None and neg-gain==m and m>0;boxes.append((lo,hi));minmargin=m if minmargin is None else min(minmargin,m)
 m=len(data(graphs[idx])[2]);assert cover_boxes(boxes,[0]*m,[2]*m);print(Path(certfile).name,'verified all boxes',len(boxes),'minMargin',minmargin)

p=Path('a21-binary-code/experiments')
g=(p/'t12-d16-graphs.g6').read_bytes().splitlines();assert len(g)==36;assert len(simple(g,p/'gram-dual-certs-6.json',6))==36
g=(p/'t11-d16-g21e31.g6').read_bytes().splitlines();assert len(g)==800;a=simple(g,p/'gram-dual-certs-12.json',12);b=simple(g,p/'gram-adaptive-certs-t11-d16-g21e31-B12.json',12,True);assert not a&b and set(range(800))-a-b=={502};branch(g,502,p/'gram-integer-branch-502-B12.json',12);print('All 800 g21e31 cases verified')
g=(p/'t11-d16-g15e21.g6').read_bytes().splitlines();assert len(g)==7 and len(simple(g,p/'gram-dual-certs-0.json',0))==7
g=(p/'t11-d16-g17e24.g6').read_bytes().splitlines();assert len(g)==73;a=simple(g,p/'gram-dual-certs-4.json',4);b=simple(g,p/'gram-adaptive-certs-t11-d16-g17e24-B4.json',4,True);assert not a&b and set(range(73))-a-b=={34,48,49,70}
for i in (34,48,70):branch(g,i,p/f'gram-integer-branch-{i}-B4.json',4)
branch(g,49,p/'gram-parity-branch-49-B4.json',4);print('All 73 g17e24 cases verified')
g=(p/'t11-d16-g19e27.g6').read_bytes().splitlines();assert len(g)==1340
a=simple(g,p/'gram-dual-certs-9.json',9);b=simple(g,p/'gram-adaptive-parity-certs-t11-d16-g19e27-B9.json',9,True);c=simple(g,p/'gram-adaptive-parity-deep-certs-t11-d16-g19e27-B9.json',9,True)
assert not (a&b or a&c or b&c)and set(range(1340))-a-b-c=={1323}
# Independently enumerate normalized cuts on the one remaining graph.
n,adj=parse(g[1323]);triples=set()
for i in range(n):
 if len(adj[i])>=3:
  triples.update((1<<i)|(1<<j)|(1<<k)for j,k in combinations(adj[i],2))
W=set()
for w in range(0,1<<n,2):
 if n*n//4-w.bit_count()*(n-w.bit_count())>18:continue
 if any(w&t in (0,t) for t in triples):continue
 W.add(w)
x=json.loads((p/'column-int-certs-t11-d16-g19e27-1323.json').read_text());assert x['result']=='closed'and W==set(x['patterns'])and len(W)==len(x['patterns'])
W=x['patterns'];m=len(W);_,edges,allowed=data(g[1323]);aid={pair:i for i,pair in enumerate(allowed)};rows=[[1]*m+[0]*len(allowed)];rhs=[21]
for i,j in combinations(range(n),2):
 row=[(w>>i^w>>j)&1 for w in W]+[0]*len(allowed)
 if (i,j)in aid:row[m+aid[i,j]]=-2
 rows.append(row);rhs.append(16 if (i,j)in edges else 10)
boxes=[]
for lo,hi,alpha,margin in x['certs']:
 assert all(isinstance(v,int)for i,v in alpha)and all(0<=i<len(rows)for i,v in alpha)
 coef=[sum(v*rows[i][j]for i,v in alpha)for j in range(len(rows[0]))];bval=sum(v*rhs[i]for i,v in alpha)
 lval=sum(v*(a if v>=0 else b)for v,a,b in zip(coef,lo,hi));hval=sum(v*(b if v>=0 else a)for v,a,b in zip(coef,lo,hi))
 assert margin==max(lval-bval,bval-hval)>0
 boxes.append((lo,hi))
assert cover_boxes(boxes,[0]*len(rows[0]),[21]*m+[2]*len(allowed))
print('All 1340 g19e27 cases verified, final column certificate has',m,'patterns and',len(boxes),'boxes')
