"""Independent conditional checker of extracted graph, including
reused cuts, all twin query orbits, chronology, and exact root.
The published/forward base lemmas remain explicit assumptions.
Validation uses the original mathematical rules, not extraction scores.
"""
import sys,json,gzip,collections
from projection_bound import below,bits,add,induced,matching_cost,TABLE,solved
from static_quick import static
from fast_projection import known
from rank2 import exact_extreme
from disk_oracle import normalize,iso
from forward_lower import same
from symmetric_prefix_certificate import cut_data,eligible_extra
exec(open('verify_projection_dom_pruning.py').read().split('proofmaps={}')[0].split('def inclusion(')[1].join([]) if False else 'def inclusion('+open('verify_projection_dom_pruning.py').read().split('def inclusion(')[1].split('proofmaps={}')[0])
with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
base={(tag,tuple(P),k):v for tag,P,k,v in G['base']}
prior={};counts=collections.Counter();forward={}
for f in ['forward-lower.json','forward-median15-sea.json']:
 forward[f]={(tuple(P),k):v for P,k,v,_ in json.load(open(f))}
def verify_base(tag,P,k,v):
 if tag=='budget':assert v<=0
 elif tag=='extreme':assert exact_extreme(P,k)>=v
 elif tag=='static':assert static(P,k)>=v
 elif tag=='matching':assert matching_cost(P) is not None and TABLE[len(P)][k-1]-matching_cost(P)>=v
 elif tag=='published-corpus-or-sym':assert known(P,k,True)>=v
 else:assert forward[tag][P,k]>=v
for (tag,P,k),v in base.items():verify_base(tag,P,k,v)
def ref(r,P,k,v):
 P,k=normalize(P,k)
 if r[0]=='base':
  _,tag,Q,j,w=r;Q=tuple(Q);assert base[tag,Q,j]>=w>=v
 else:
  assert r[0]=='node';Q,j,w=prior[tuple(r[1:])];assert w>=v
 Q,j=normalize(Q,j)
 assert len(P)==len(Q) and k==j and (same(P,k,Q,j) or inclusion(P,Q) is not None or (k==len(P)+1-k and inclusion(below(P),Q) is not None)),(P,k,v,r)
for sid,i,R in G['nodes']:
 key=(sid,i);assert key not in prior
 P=tuple(R['P']);k=R['k'];b=R['b'];tag,*w=R['rule'];n=len(P);counts[tag]+=1
 if tag=='budget':assert b<0
 elif tag=='static':assert static(P,k)>b
 elif tag=='ref':ref(w[0],P,k,b+1)
 elif tag=='opening':
  path,r=w;Q=(0,)*n
  for x,y in path:
   A=add(Q,x,y);C=add(Q,y,x);assert iso(A,C);Q=A
  assert Q==P;ref(r,(0,)*n,k,b+1+len(path))
 elif tag=='project':
  D,U,c,r=w;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc>=c;ref(r,Q,j,b+1-c)
 else:
  assert tag=='branch' and not solved(P,k)
  B=below(P);classes=[(P[a],B[a])for a in range(n)]
  required={tuple(sorted((classes[a],classes[d])))for a in range(n)for d in range(a+1,n)if not((P[a]|B[a])>>d&1)}
  got=set()
  for mode,x,y,*a in w[0]:
   assert x!=y and not((P[x]|B[x])>>y&1)
   g=tuple(sorted((classes[x],classes[y])));assert g not in got;got.add(g)
   if mode=='direct':
    d,r=a;assert d in (0,1);Q=add(P,x,y)if d==0 else add(P,y,x);ref(r,Q,k,b)
   else:
    D,U,c,side,r=a;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c
    if mode=='extra':assert eligible_extra(x,y,D,U,S,X,Y);ref(r,Q,j,b-c)
    else:
     assert mode=='retained' and S>>x&1 and S>>y&1 and side in (0,1)
     em=list(bits(S));u,v=em.index(x),em.index(y);Q=add(Q,u,v)if side==0 else add(Q,v,u);ref(r,Q,j,b-c)
  assert got==required,(key,len(got),len(required))
 prior[key]=(P,k,b+1)
 if len(prior)%1000==0:print('verified',len(prior),flush=True)
P,k,v=prior[tuple(G['root'])];assert P==(0,)*14 and k==7 and v==25
assert all(tag in ('static','extreme','budget')for tag,_,_ in base)
print('VERIFIED conditional graph',len(prior),'nodes',len(base),'base contracts',counts,collections.Counter(tag for tag,_,_ in base))
