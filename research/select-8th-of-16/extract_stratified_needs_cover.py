"""Extract only lower contracts actually used by one representative per
twin query class. For retained first-query exclusions the projected
child lower bound suffices, not a redundant whole-state lower bound.
Matching states are reduced to a strict antichain lower contract.
All transforms have corresponding Lean rules.
"""
import sys,json,collections
from projection_bound import below,bits,add,matching_cost,TABLE
from static_quick import static
from disk_oracle import normalize
from rank2 import exact_extreme
from symmetric_prefix_certificate import cut_data,eligible_extra
from pathlib import Path

needs={};analytic=0;matches=0;counts=collections.Counter();total=0
def need(p,k,v):
 global analytic,matches,total
 p,k=normalize(tuple(p),k)
 if v<=0:return
 total+=1
 ex=exact_extreme(p,k)
 if ex is not None and ex>=v:analytic+=1;return
 if static(p,k)>=v:analytic+=1;return
 c=matching_cost(p)
 if c is not None and c>0 and TABLE[len(p)][k-1]>=v+c:
  matches+=1;p=(0,)*len(p);v+=c
 needkey=(p,k);needs[needkey]=max(needs.get(needkey,0),v)
def run(f):
 d=json.load(open(f));A=d['nodes'];seen=set()
 def rec(i):
  if i in seen:return
  seen.add(i);r=A[i];p=tuple(r['P']);k=r['k'];b=r['b'];w=r.get('terminal')
  if w:
   if w is True:need(p,k,b+1)
   elif w[0]=='known':need(p,k,b+1)
   elif w[0]=='projection':
    _,D,U,c,v=w;S,k2,X,Y,cc,Q=cut_data(p,D,U,k);assert c==cc;need(Q,k2,b+1-c)
   elif w[0] in ('static','budget'):pass
   else:raise ValueError(w)
   return
  B=below(p);classes=[(p[x],B[x])for x in range(len(p))];groups=collections.defaultdict(list)
  for x,y,dr,j,*w in r['rejects']:groups[tuple(sorted((classes[x],classes[y])))].append((x,y,dr,j,w))
  def score(row):
   x,y,dr,j,w=row
   if dr>=0:return (2,0,0)
   if not w:return (5,0,0)
   D,U,c,v,kind,_,_=w
   return (0 if kind==1 else 1,len(p)-(D|U).bit_count(),v)
  # A valid extra-query cut is reusable for *any* of the query
  # classes it excludes, not just the triggering original row.
  # Choose a small set cover from recorded cuts before retaining
  # individual witnesses. No new lower input is assumed.
  extra={}
  for rs in groups.values():
   for x,y,dr,j,w in rs:
    if dr<0 and w:
     D,U,c,v,kind,side,h=w
     if kind==1:
      S,k2,X,Y,cc,Q=cut_data(p,D,U,k);assert cc==c and v+c==b
      extra[D,U]=(S,k2,X,Y,Q,v)
  uncovered=set(groups)
  candidates=[]
  for (D,U),(S,k2,X,Y,Q,v) in extra.items():
   cover={g for g,rs in groups.items() if any(eligible_extra(x,y,D,U,S,X,Y) for x,y,*_ in rs)}
   if cover:candidates.append((cover,D,U,Q,k2,v))
  while candidates and uncovered:
   cover,D,U,Q,k2,v=max(candidates,key=lambda a:(len(a[0]&uncovered),-len(a[3]),-a[5]))
   hit=cover&uncovered
   if not hit:break
   need(Q,k2,v)
   uncovered-=hit
  for g,rs in groups.items():
   if g not in uncovered:continue
   x,y,dr,j,w=min(rs,key=score)
   if dr>=0:rec(j);continue
   D,U,c,v,kind,side,h=w;S,k2,X,Y,cc,Q=cut_data(p,D,U,k);assert c==cc and v+c==b
   if kind==1:need(Q,k2,b-c)
   else:
    em=list(bits(S));a,d=em.index(x),em.index(y);need(add(Q,a,d)if side==0 else add(Q,d,a),k2,b-c)
 for i in d.get('roots',[d['root']]):rec(i)
 print(f,'used nodes',len(seen),'of',len(A), 'current needs',len(needs),file=sys.stderr)
for f in sys.argv[1:-1]:run(f)
with open(sys.argv[-1],'w')as f:
 for i,((p,k),v) in enumerate(sorted(needs.items(),key=lambda a:(len(a[0][0]),a[0][1],a[1],a[0][0]))):
  print(i,len(p),k,v,*p,file=f);counts[len(p)]+=1
print('raw',total,'analytic',analytic,'matching transfers',matches,'unique raw normalized',len(needs),'sizes',counts,file=sys.stderr)
