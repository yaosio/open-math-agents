"""Select a cheaper already-proved adverse outcome per first-query
orbit. The proof search's originally chosen child need not minimize the
certificate. All substitutions point strictly backward and are
independently replayed; no new numerical lower assumption is introduced."""
import json,gzip,collections,sys,time,math
from known_quick import normalize,hashp,same
from chronological_dominance import remember,find
from static_quick import static
from rank2 import exact_extreme
from projection_bound import add,below,bits
from symmetric_prefix_certificate import cut_data
t=time.monotonic();G=json.load(gzip.open(sys.argv[1],'rt'));outpath=sys.argv[2]
def key(r):return tuple(r[1:])if r[0]=='node' else (r[0],r[1],tuple(r[2]),r[3],r[4])
def refs(w):
 if w[0]=='ref':return [w[1]]
 if w[0]=='project':return [w[4]]
 if w[0]=='opening':return [w[2]]
 if w[0]=='branch':return [m[-1]for m in w[1]]
 return []
use=collections.Counter(key(r)for _,_,a in G['nodes']for r in refs(a['rule']))
cost={};base={}
for tag,P,k,v in G['base']:
 P=tuple(P);base[tag,P,k]=max(base.get((tag,P,k),-10**9),v);p,j=normalize(P,k);remember(p,j,v,['base',tag,P,k,v])
stats=collections.Counter()
def score(r,rulecost=0):
 if r[0]=='base':return 0.2+rulecost
 q=key(r);return math.log1p(cost.get(q,1e9))/(1+0.15*math.log1p(use[q]))+rulecost
def lookup(P,k,v):
 P,k=normalize(P,k)
 return find(P,k,v,80)
for sid,i,a in G['nodes']:
 P=tuple(a['P']);k=a['k'];b=a['b'];tag,*w=a['rule']
 if tag=='branch':
  moves=[]
  for m in w[0]:
   kind,x,y,*d=m;best=m;bestscore=score(m[-1],0 if kind=='direct' else 0.4)
   if kind in ('direct','retained'):
    # Opposite direction, keeping the current cut (if any).
    if kind=='direct':
     side,r=d;Q=add(P,y,x)if side==0 else add(P,x,y);j=k;v=b
     new=lambda rr:[kind,x,y,1-side,rr]
    else:
     D,U,c,side,r=d;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert c==cc
     em=list(bits(S));u,z=em.index(x),em.index(y);Q=add(Q,z,u)if side==0 else add(Q,u,z);v=b-c
     new=lambda rr:[kind,x,y,D,U,c,1-side,rr]
    rr=lookup(Q,j,v)
    if rr is not None and score(rr,0 if kind=='direct'else 0.4)<bestscore:
     best=new(rr);bestscore=score(rr,0 if kind=='direct'else 0.4);stats['alternate']+=1
   if False: # keep shared projected cut unless changing outcome only
    # If a direct known adverse child is cheaper, eliminate the cut
    # and its extra validation work.
    for side,Q in enumerate((add(P,x,y),add(P,y,x))):
     rr=lookup(Q,k,b)
     if rr is not None and score(rr)<bestscore:
      best=['direct',x,y,side,rr];bestscore=score(rr);stats['direct replacement']+=1
   moves.append(best)
  a['rule']=['branch',moves]
 rr=['node',sid,i];cc=refs(a['rule'])
 cost[sid,i]=min(10**9,1+sum(cost.get(key(r),0)for r in {key(x):x for x in cc if x[0]=='node'}.values()))
 p,j=normalize(P,k);remember(p,j,b+1,rr)
 if len(cost)%5000==0:print('processed',len(cost),stats,'sec',round(time.monotonic()-t,1),flush=True)
nd={(sid,i):a for sid,i,a in G['nodes']};needed=set();bb=set();stack=[['node',*G['root']]]
while stack:
 r=stack.pop()
 if r[0]=='base':bb.add((r[1],tuple(r[2]),r[3]));continue
 q=tuple(r[1:])
 if q in needed:continue
 needed.add(q);stack.extend(refs(nd[q]['rule']))
nodes=[row for row in G['nodes']if tuple(row[:2])in needed]
with gzip.open(outpath,'wt')as f:json.dump(dict(root=G['root'],nodes=nodes,base=[[tag,P,k,v]for (tag,P,k),v in base.items()if(tag,P,k)in bb]),f,separators=(',',':'))
print('COMPRESSED',len(G['nodes']),'->',len(nodes),'base',len(bb),stats,'sec',round(time.monotonic()-t,1),flush=True)
