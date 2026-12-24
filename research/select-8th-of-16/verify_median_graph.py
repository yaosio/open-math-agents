"""Independent checker of the complete 14-key median lower proof.
No numerical table or earlier proof-search corpus is consulted.
Every terminal is an analytical witness or exact rank-one/two bound.
"""
import sys,json,gzip,collections
from projection_bound import below,bits,add,induced,static,solved
from rank2 import exact_extreme
from disk_oracle import normalize,iso,degree_key
def same(P,k,Q,j):
 return len(P)==len(Q) and k==j and ((degree_key(P,k)==degree_key(Q,j) and iso(P,Q)) or (k==len(P)+1-k and degree_key(below(P),k)==degree_key(Q,j) and iso(below(P),Q)))
from symmetric_prefix_certificate import cut_data,eligible_extra
def inclusion(p,q):
 n=len(p);B=below(p);C=below(q);d=[(p[i].bit_count(),B[i].bit_count())for i in range(n)];e=[(q[i].bit_count(),C[i].bit_count())for i in range(n)]
 cand=[[j for j in range(n)if d[i][0]<=e[j][0] and d[i][1]<=e[j][1]]for i in range(n)]
 if any(not a for a in cand):return None
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any(f[u]>=0 and ((p[i]>>u&1 and not(q[j]>>f[u]&1)) or (p[u]>>i&1 and not(q[f[u]]>>j&1)))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|(1<<j)):return True
   f[i]=-1
  return False
 if go(0,0):return f
 return None

with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
base={(tag,tuple(P),k):v for tag,P,k,v in G['base']}
prior={};counts=collections.Counter()
def verify_base(tag,P,k,v):
 if tag=='budget':assert v<=0
 elif tag=='extreme':
  e=exact_extreme(P,k);assert e is not None and e>=v
 elif tag=='static':assert static(P,k)>=v
 else:raise ValueError(('forbidden unproved base',tag,P,k,v))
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
print('VERIFIED unconditional computational graph',len(prior),'nodes',len(base),'base contracts',counts,collections.Counter(tag for tag,_,_ in base))
