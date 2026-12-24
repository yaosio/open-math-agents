"""Assemble the entire stratified 14-key median refutation without
numerical reference-table assumptions. Every compression edge is
validated by a separate verifier; all roots point to analytic base
or strictly smaller already-proved states, plus checked opening
transfers. Only the search heuristic used the numerical corpus.
"""
import json,gzip,collections,sys,glob,time
from pathlib import Path
from functools import lru_cache
from projection_bound import below,bits,add,induced,matching_cost,TABLE
from static_quick import static
from rank2 import exact_extreme
from disk_oracle import normalize,degree_key,iso
from known_quick import same
from symmetric_prefix_certificate import cut_data,eligible_extra
t=time.monotonic()
def key(P,k):
 z=degree_key(P,k)
 if k==len(P)+1-k:z=min(z,degree_key(below(P),k))
 return z
def claims(f):
 d={}
 for l in open(f):
  i,n,k,v,*P=map(int,l.split());assert len(P)==n;d[i]=(tuple(P),k,v)
 return d
def incl(P,Q):
 B=below(P);C=below(Q);n=len(P)
 if len(Q)!=n:return None
 cand=[[j for j in range(n) if P[i].bit_count()<=Q[j].bit_count() and B[i].bit_count()<=C[j].bit_count()]for i in range(n)]
 if any(not x for x in cand):return None
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any((P[i]>>u&1 and not(Q[j]>>f[u]&1))or(P[u]>>i&1 and not(Q[f[u]]>>j&1))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|1<<j):return True
  f[i]=-1
  return False
 if go(0,0):return f
 return None
class Layer:
 def __init__(self,prefix,folder,num):
  self.num=num;self.prefix=prefix;self.D=claims(prefix+'-dedup.txt');self.idx=collections.defaultdict(list)
  for i,(P,k,v)in self.D.items():self.idx[key(P,k)].append((i,P,k,v))
  self.map={}
  for l in open(prefix+'-dom.txt'):
   a=l.split()
   if a[0]=='DROP':
    i,j=int(a[1]),int(a[3]);p,k,v=self.D[i];q,h,w=self.D[j];f=list(map(int,a[4:]));assert k==h and w>=v and sorted(f)==list(range(len(p)))
    assert all(not(p[x]>>y&1)or q[f[x]]>>f[y]&1 for x in range(len(p))for y in range(len(p)))
    self.map[i]=('ref',j)
  for l in open(prefix+'-pruned.txt'):
   a=l.split();tag=a[0];i=int(a[1])
   if tag=='PROJECT':self.map[i]=('project',*map(int,a[2:]))
   elif tag=='DIRECT':self.map[i]=('ref',int(a[2]))
   else:assert tag=='KEEP'
  self.sym={}
  if num==1:
   for l in open('known-median-sym.txt'):
    a=l.split()
    if a[0]!='SYM':continue
    i,t,v=map(int,a[1:4]);n=len(self.D[i][0]);Q=tuple(map(int,a[4:4+n]));f=list(map(int,a[4+n:]));self.sym[i]=(t,v,Q,f)
  self.roots={}
  for fn in sorted(glob.glob(folder+'/*.json')):
   if 'corrected-matching' in fn:continue
   d=loadD(fn);ids=list(map(int,open(fn+'.ids')))
   for i,j in zip(ids,d['roots']):self.roots[i]=(fn,j)
  print('layer',num,len(self.D),'dedup',len(self.map),'mapping',len(self.roots),'roots',flush=True)
 def find(self,P,k,v):
  for i,Q,j,w in self.idx.get(key(P,k),()):
   if w>=v and same(P,k,Q,j):return i
  return None
@lru_cache(maxsize=8)
def loadD(f):return json.load(open(f))
L={1:Layer('known-median','stratified-median',1),2:Layer('median-layer2-cover','stratified-median2',2)}
for l in range(3,8):L[l]=Layer(f'median-layer{l}',f'stratified-median{l}',l)
nodes=[];seen={};bases={};active=set();serial=0;counts=collections.Counter()
est=collections.defaultdict(list)
def established(P,k,v):
 P,k=normalize(P,k);kb=key(P,k)
 for Q,j,w,r in est.get(kb,()):
  if w>=v and same(P,k,Q,j):return r
 return None
def record(P,k,v,r):
 P,k=normalize(P,k);est[key(P,k)].append((P,k,v,r))
 return r
def base(tag,P,k,v):
 r=established(P,k,v)
 if r:return r
 q=(tag,P,k);bases[q]=max(bases.get(q,0),v)
 return record(P,k,v,['base',tag,P,k,v])
def emit(P,k,v,rule):
 r=established(P,k,v)
 if r:return r
 if rule[0]=='ref':return record(P,k,v,rule[1])
 i=len(nodes);nodes.append([0,i,dict(P=P,k=k,b=v-1,rule=rule)])
 counts[rule[0]]+=1
 if i%1000==0:print('assembled',i,'analytic',len(bases),'sec',round(time.monotonic()-t,1),flush=True)
 return record(P,k,v,['node',0,i])
def analytic(P,k,v):
 if v<=0:return base('budget',P,k,v)
 e=exact_extreme(P,k)
 if e is not None and e>=v:return base('extreme',P,k,v)
 if static(P,k)>=v:return base('static',P,k,v)
 return None
def opening(P,k,v,path,r):
 Q=(0,)*len(P)
 for x,y in path:
  A=add(Q,x,y);B=add(Q,y,x);assert iso(A,B);Q=A
 assert Q==P
 return emit(P,k,v,['opening',path,r])
special={}
for f in ['no14-root-proof.json','no13-root-proof.json','no12-root-proof.json','no13-rank6-proof.json']:
 d=loadD(f);i=d.get('root',d.get('roots',[0])[0]);r=d['nodes'][i];special[tuple(r['P']),r['k']]=(r['b']+1,f,i)
f='stratified-median/corrected-matching.json'
for j in loadD(f)['roots']:
 r=loadD(f)['nodes'][j];P,k=normalize(tuple(r['P']),r['k']);special[P,k]=(r['b']+1,f,j)
def specialLookup(P,k,v):
 for (Q,j),(w,f,i)in special.items():
  if w>=v and same(P,k,Q,j):return (w,f,i)
 return None
@lru_cache(maxsize=200000)
def resolve(P,k,v,layer):
 P,k=normalize(P,k)
 a=established(P,k,v) or analytic(P,k,v)
 if a:return a
 sp=specialLookup(P,k,v)
 if sp:
  _,f,j=sp;return proofnode(f,j,1 if f.startswith('no')else 2,False if f.startswith('no')else True)
 c=matching_cost(P)
 if c and TABLE[len(P)][k-1]>=v+c:
  r=resolve((0,)*len(P),k,v+c,layer)
  path=[(i,j)for i,x in enumerate(P)for j in bits(x)]
  return opening(P,k,v,path,r)
 if layer not in L:raise ValueError(('unresolved terminal',P,k,v,layer))
 i=L[layer].find(P,k,v)
 if i is None:raise ValueError(('missing normalized target',P,k,v,layer))
 return use_id(layer,i)
@lru_cache(maxsize=None)
def use_id(l,i):
 M=L[l];P,k,v=M.D[i]
 a=established(P,k,v) or analytic(P,k,v)
 if a:return a
 sp=specialLookup(P,k,v)
 if sp:
  _,f,j=sp;return proofnode(f,j,1 if f.startswith('no')else 2,False if f.startswith('no')else True)
 if i in M.map:
  tag,*args=M.map[i]
  if tag=='project':
   D,U,c,ref=args;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc>=c
   q,h=normalize(Q,j);need=v-c
   r=analytic(q,h,need)if ref<0 else use_id(l,ref)
   assert r is not None
   return emit(P,k,v,['project',D,U,c,r])
  ref=args[0];r=analytic(P,k,v)if ref<0 else use_id(l,ref)
  assert r is not None
  return emit(P,k,v,['ref',r])
 if i in M.sym:
  t,w,Q,f=M.sym[i];assert w==v+t
  assert sorted(f)==list(range(len(P))) and all(not(P[x]>>y&1)or Q[f[x]]>>f[y]&1 for x in range(len(P))for y in range(len(P)))
  path=next(path for R,s,path in json.load(open(f'symmetric-{len(P)}.json'))if tuple(R)==Q and s==t)
  r=resolve((0,)*len(P),k,w,l);r=opening(Q,k,v,path,r)
  return emit(P,k,v,['ref',r])
 if i not in M.roots:raise ValueError(('missing retained root',l,i,P,k,v))
 f,j=M.roots[i];return proofnode(f,j,l+1,True)
@lru_cache(maxsize=None)
def proofnode(f,i,layer,cover):
 r=loadD(f)['nodes'][i];P=tuple(r['P']);k=r['k'];b=r['b'];v=b+1
 a=established(P,k,v) or analytic(P,k,v)
 if a:return a
 w=r.get('terminal')
 if w:
  if w is True or w[0]=='known':return resolve(P,k,v,layer)
  if w[0]=='projection':
   _,D,U,c,_=w;S,j,X,Y,cc,Q=cut_data(P,D,U,k);assert cc==c
   return emit(P,k,v,['project',D,U,c,resolve(Q,j,v-c,layer)])
  raise ValueError(('terminal',f,i,w))
 B=below(P);cls=[(P[x],B[x])for x in range(len(P))];groups=collections.defaultdict(list)
 for x,y,dr,j,*w in r['rejects']:groups[tuple(sorted((cls[x],cls[y])))].append((x,y,dr,j,w))
 def score(row):
  x,y,dr,j,w=row
  if dr>=0:return (2,0,0)
  if not w:return (5,0,0)
  D,U,c,v,kind,_,_=w
  return (0 if kind==1 else 1,len(P)-(D|U).bit_count(),v)
 moves=[];uncovered=set(groups)
 if cover:
  extra={}
  for rs in groups.values():
   for x,y,dr,j,w in rs:
    if dr<0 and w:
     D,U,c,v0,kind,side,h=w
     if kind==1:
      S,j2,X,Y,cc,Q=cut_data(P,D,U,k);assert c==cc and v0+c==b
      extra[D,U]=(S,j2,X,Y,Q,v0,c)
  candidates=[]
  for (D,U),(S,j2,X,Y,Q,v0,c)in extra.items():
   hit={g:next(((x,y)for x,y,*_ in rs if eligible_extra(x,y,D,U,S,X,Y)),None)for g,rs in groups.items()}
   hit={g:m for g,m in hit.items()if m is not None}
   if hit:candidates.append((hit,D,U,Q,j2,v0,c))
  while candidates and uncovered:
   cover0,D,U,Q,j2,v0,c=max(candidates,key=lambda a:(len(a[0].keys()&uncovered),-len(a[3]),-a[5]))
   hit=cover0.keys()&uncovered
   if not hit:break
   rr=resolve(Q,j2,v0,layer)
   for g in sorted(hit):
    x,y=cover0[g];moves.append(['extra',x,y,D,U,c,0,rr])
   uncovered-=hit
 for g,rs in groups.items():
  if g not in uncovered:continue
  x,y,dr,j,w=min(rs,key=score)
  if dr>=0:moves.append(['direct',x,y,dr,proofnode(f,j,layer,cover)]);continue
  D,U,c,v0,kind,side,h=w;S,j2,X,Y,cc,Q=cut_data(P,D,U,k);assert c==cc and v0+c==b
  if kind==1:moves.append(['extra',x,y,D,U,c,side,resolve(Q,j2,v0,layer)])
  else:
   em=list(bits(S));u,z=em.index(x),em.index(y);Q=add(Q,u,z)if side==0 else add(Q,z,u)
   moves.append(['retained',x,y,D,U,c,side,resolve(Q,j2,v0,layer)])
 return emit(P,k,v,['branch',moves])
root=proofnode('no14-root-proof.json',loadD('no14-root-proof.json')['root'],1,False)
assert root[0]=='node'
with gzip.open('median14-compact-graph.json.gz','wt')as f:json.dump(dict(root=root[1:],nodes=nodes,base=[[tag,P,k,v]for (tag,P,k),v in bases.items()]),f,separators=(',',':'))
print('ASSEMBLED median14',len(nodes),'nodes',len(bases),'analytic bases',counts,'sec',time.monotonic()-t,flush=True)
