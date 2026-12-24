"""Streaming independent replay of the proposed numerical-input-free
Fin16 certificate. Checks chronology, relation-inclusion transfers,
projection cuts, twin orbit coverage, and analytic bases. No numeric
oracle is accessed. This is an ordinary computational proof checker,
not the complete Lean proof.
"""
import gzip,json,sys,collections,time,os
os.environ.setdefault('SELECTION_NORMAL_CACHE','1')
from functools import lru_cache
from chronological_dominance import inclusion as native_inclusion
from projection_bound import below,bits,induced,add,static,solved
from rank2 import exact_extreme
from disk_oracle import normalize,iso

def eligible_extra(i,j,D,U,S,X,Y):
 m=(1<<i)|(1<<j)
 if m&S==m:return False
 if m&D==m:return m&X!=m
 if m&U==m:return m&Y!=m
 if m&D and m&U:return True
 if m&D:return not(m&X)
 if m&U:return not(m&Y)
 return False

def cut_data(P,D,U,k):
 n=len(P);B=below(P);full=(1<<n)-1
 assert D&U==0 and not((D|U)&~full)
 assert all(not(B[x]&~D) for x in bits(D))
 assert all(not(P[x]&~U) for x in bits(U))
 S=full^(D|U);k2=k-D.bit_count();assert 1<=k2<=S.bit_count()
 X=sum(1<<i for i in bits(D) if not(P[i]&~U))
 Y=sum(1<<i for i in bits(U) if not(B[i]&~D))
 c=X.bit_count()+Y.bit_count();return S,k2,X,Y,c,induced(P,S)


# Read one JSON item at a time: no giant graph object in memory.
def stream_items(path):
 dec=json.JSONDecoder()
 with gzip.open(path,'rt')as f:
  buf=f.read(65536);token='{"root":';assert buf.startswith(token);buf=buf[len(token):]
  root,end=dec.raw_decode(buf);buf=buf[end:];assert buf.startswith(',"nodes":[');buf=buf[len(',"nodes":['):]
  yield 'root',root
  mode='node'
  while True:
   buf=buf.lstrip()
   if not buf:buf=f.read(65536);continue
   if buf[0]==',':buf=buf[1:];continue
   if buf[0]==']':
    buf=buf[1:]
    if mode=='node':
     while len(buf)<9:buf+=f.read(65536)
     assert buf.startswith(',"base":[');buf=buf[len(',"base":['):];mode='base';continue
    break
   while True:
    try:obj,end=dec.raw_decode(buf);break
    except json.JSONDecodeError:
     chunk=f.read(65536);assert chunk;buf+=chunk
   buf=buf[end:];yield mode,obj
t=time.monotonic();prior={};checked_base={};base_list={};counts=collections.Counter()
def valid_poset(P,k):
 n=len(P);assert 1<=k<=n
 assert all(not(row>>n) and not(row>>i&1) and all(not(P[j]&~row) for j in bits(row)) for i,row in enumerate(P))
def verify_base(tag,P,k,v):
 q=(tag,P,k)
 if checked_base.get(q,-10**9)>=v:return
 if tag!='budget':valid_poset(P,k)
 if tag=='budget':assert v<=0
 elif tag=='extreme':
  e=exact_extreme(P,k);assert e is not None and e>=v
 elif tag=='static':assert static(P,k)>=v
 else:raise ValueError(('forbidden numerical terminal',tag,P,k,v))
 checked_base[q]=v
@lru_cache(maxsize=100000)
def checked_inclusion(P,k,Q,j):
 if len(P)!=len(Q) or k!=j:return False
 if P==Q:return True
 for p in (P,below(P)) if k==len(P)+1-k else (P,):
  f=native_inclusion(p,Q)
  if f is None:continue
  # Never trust the native search answer: verify the explicit map
  # in the independent replay implementation.
  assert sorted(f)==list(range(len(P)))
  assert all(Q[f[x]]>>f[y]&1 for x,row in enumerate(p)for y in bits(row))
  return True
 return False
def ref(r,P,k,v):
 P,k=normalize(P,k)
 if r[0]=='base':
  _,tag,Q,j,w=r;Q=tuple(Q);assert w>=v;verify_base(tag,Q,j,w)
 else:
  assert r[0]=='node';Q,j,w=prior[tuple(r[1:])];assert w>=v
 Q,j=normalize(Q,j)
 assert checked_inclusion(P,k,Q,j),(P,k,v,r)
for mode,obj in stream_items(sys.argv[1]):
 if mode=='root':root=tuple(obj);continue
 if mode=='base':
  tag,P,k,v=obj;P=tuple(P);base_list[tag,P,k]=v
  continue
 sid,i,R=obj;key=(sid,i);assert key not in prior
 P=tuple(R['P']);k=R['k'];b=R['b'];tag,*w=R['rule'];n=len(P);counts[tag]+=1
 if tag!='budget':valid_poset(P,k)
 if b>=0:assert not solved(P,k)
 if tag=='budget':assert b<0
 elif tag=='static':assert static(P,k)>b
 elif tag=='ref':ref(w[0],P,k,b+1)
 elif tag=='adjacent-median':
  # Kernel-verified adjacent_rank_plus_two (PairedTransfer.lean):
  # a lower bound B on both neighboring ranks of an even antichain
  # implies the middle rank of the odd antichain needs B+2.
  assert n>=3 and n%2==1 and k==(n+1)//2 and P==(0,)*n
  ref(w[0],(0,)*(n-1),k-1,b-1)
 elif tag=='opening':
  path,r=w;Q=(0,)*n
  for x,y in path:
   A=add(Q,x,y);C=add(Q,y,x);assert iso(A,C);Q=A
  assert Q==P;ref(r,(0,)*n,k,b+1+len(path))
 elif tag=='project':
  D,U,c,r=w;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert c<=cc;ref(r,Q,j,b+1-c)
 else:
  assert tag in ('branch','grouped') and not solved(P,k)
  B=below(P);classes=[(P[a],B[a])for a in range(n)]
  required={tuple(sorted((classes[a],classes[d])))for a in range(n)for d in range(a+1,n)if not((P[a]|B[a])>>d&1)}
  got=set();cutcache={};extrachecked=set()
  if tag=='grouped':
   groups,w0=w
   for D,U,c,rev,f,r,ps in groups:
    S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c
    if r[0]=='base':
     _,baseTag,T,h,v=r;T=tuple(T);verify_base(baseTag,T,h,v)
    else:
     assert r[0]=='node';T,h,v=prior[tuple(r[1:])]
    T,h=normalize(T,h)
    assert v>=b-c and h==(len(Q)+1-j if rev else j)
    assert len(T)==len(Q) and sorted(f)==list(range(len(Q)))
    A=below(Q) if rev else Q
    assert all(T[f[a]]>>f[d]&1 for a,row in enumerate(A)for d in bits(row))
    em=list(bits(S));idx={u:a for a,u in enumerate(em)}
    for x,y in ps:
     assert x!=y and not((P[x]|B[x])>>y&1)
     g=tuple(sorted((classes[x],classes[y])));assert g not in got;got.add(g)
     if S>>x&1 and S>>y&1:
      a,d=f[idx[x]],f[idx[y]];assert T[a]>>d&1 or T[d]>>a&1
     else:assert eligible_extra(x,y,D,U,S,X,Y)
  else:w0=w[0]
  for move,x,y,*a in w0:
   assert x!=y and not((P[x]|B[x])>>y&1)
   g=tuple(sorted((classes[x],classes[y])));assert g not in got;got.add(g)
   if move=='direct':
    side,r=a;assert side in (0,1);Q=add(P,x,y)if side==0 else add(P,y,x);ref(r,Q,k,b)
   else:
    D,U,c,side,r=a
    cutkey=(D,U)
    if cutkey not in cutcache:cutcache[cutkey]=cut_data(P,D,U,k)
    S,j,X,Y,cc,Q=cutcache[cutkey];assert cc==c
    if move=='extra':
     assert eligible_extra(x,y,D,U,S,X,Y)
     rr=tuple(r[1:]) if r[0]=='node' else (r[1],tuple(r[2]),r[3],r[4])
     ek=(D,U,c,r[0],rr)
     if ek not in extrachecked:ref(r,Q,j,b-c);extrachecked.add(ek)
    else:
     assert move=='retained' and S>>x&1 and S>>y&1 and side in (0,1)
     em=list(bits(S));u,d=em.index(x),em.index(y);Q=add(Q,u,d)if side==0 else add(Q,d,u);ref(r,Q,j,b-c)
  assert got==required,(key,len(got),len(required))
 prior[key]=(P,k,b+1)
 if len(prior)%2000==0:print('verified',len(prior),'base claims',len(checked_base),'sec',round(time.monotonic()-t,1),flush=True)
assert prior[root]==(((0,)*14,7,25) if len(sys.argv)>2 and sys.argv[2]=="median" else ((0,)*16,8,29))
assert all(base_list.get(key,-10**9)>=v for key,v in checked_base.items())
print('VERIFIED UNCONDITIONAL root graph',len(prior),'nodes',len(checked_base),'used bases',counts,collections.Counter(tag for tag,_,_ in checked_base),'seconds',time.monotonic()-t,flush=True)
