"""Independently validate the initial root-obligation preparation,
including opening transfers, analytical bases and explicit maps to the
unconditional 14-key median graph. Requests marked target are NOT
assumed proved here."""
import gzip,json,collections,time
from disk_oracle import normalize
from known_quick import hashp,same
from projection_bound import below,bits,add,static
from rank2 import exact_extreme
from chronological_dominance import inclusion
from pathlib import Path
def load(f):
 d={}
 for l in open(f):
  i,n,k,v,*P=map(int,l.split());assert len(P)==n;d[i]=(tuple(P),k,v)
 return d
orig=load('root-condensed-with-median.json.gz.obligations')
T=load('root-remaining-needs.txt');idx=collections.defaultdict(list)
for i,(P,k,v)in T.items():idx[hashp(P,k),k].append((i,P,k,v))
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
nodes={(sid,i):(tuple(r['P']),r['k'],r['b']+1)for sid,i,r in G['nodes']}
base={(tag,tuple(P),k):v for tag,P,k,v in G['base']};del G
def mapcheck(P,k,v,Q,j,w):
 P,k=normalize(P,k);Q,j=normalize(Q,j);assert len(P)==len(Q) and w>=v
 rev=False
 if k!=j:assert k+j==len(P)+1;P=below(P);rev=True
 f=inclusion(P,Q)
 if f is None and 2*j==len(P)+1:P=below(P);f=inclusion(P,Q);rev=not rev
 assert f is not None and sorted(f)==list(range(len(P))) and all(Q[f[x]]>>f[y]&1 for x,row in enumerate(P)for y in bits(row))
 return rev,f
def target(P,k,v):
 P,k=normalize(P,k)
 for i,Q,j,w in idx.get((hashp(P,k),k),()):
  if w>=v and same(P,k,Q,j):return [i,mapcheck(P,k,v,Q,j,w)]
 raise ValueError(('missing target',P,k,v))
def resolve(P,k,v,r):
 P,k=normalize(P,k);tag,*a=r
 if tag=='target':
  Q,j,w=a;return ['target',target(tuple(Q),j,w),mapcheck(P,k,v,tuple(Q),j,w)]
 if tag=='median-proof':
  rr=a[0]
  if rr[0]=='node':Q,j,w=nodes[tuple(rr[1:])]
  else:
   assert rr[0]=='base';tt,Q,j,w=rr[1:];Q=tuple(Q);assert base[tt,Q,j]>=w
  return ['median',rr,mapcheck(P,k,v,Q,j,w)]
 if tag=='derived15':
  j,w=a;assert P==(0,)*15 and k==j and w>=v and ((j==8 and w<=27)or(j==7 and w<=26));return r
 if tag=='analytic':
  tt,Q,j,w=a;Q=tuple(Q);assert w>=v;mp=mapcheck(P,k,v,Q,j,w)
  if tt=='static':assert static(Q,j)>=w
  else:
   assert tt=='extreme';e=exact_extreme(Q,j);assert e is not None and e>=w
  return [r,mp]
 assert tag.startswith('opening'),(tag,a)
 Q,j,w,path,*rest=a;Q=tuple(Q);assert j==k and w>=v;mp=mapcheck(P,k,v,Q,j,w)
 old=(0,)*len(Q);maps=[]
 for x,y in path:
  A=add(old,x,y);B=add(old,y,x)
  assert sum(z.bit_count() for z in A)==sum(z.bit_count() for z in B)
  f=inclusion(A,B);assert f is not None and sorted(f)==list(range(len(A))) and all(B[f[u]]>>f[vv]&1 for u,row in enumerate(A)for vv in bits(row))
  maps.append(f);old=A
 assert old==Q
 q0=(0,)*len(Q);need=w+len(path)
 if tag=='opening-target':
  R,h,u=rest;assert tuple(R)==q0 and h==k and u==need
  sub=target(q0,k,need)
 else:sub=resolve(q0,k,need,rest[0])
 return ['opening',mp,path,maps,sub]
stats=collections.Counter();seen=set();t=time.monotonic()
with gzip.open('root-remaining-needs.txt.maps.gz','rt')as f:maps=json.load(f)
with gzip.open('root-prepare-verified.jsonl.gz','wt')as f:
 for i,r in maps:
  assert i not in seen;seen.add(i);P,k,v=orig[i];m=resolve(P,k,v,r);stats[r[0]]+=1
  f.write(json.dumps([i,m],separators=(',',':'))+'\n')
assert seen==set(orig)
print('VERIFIED root preparation',len(orig),stats,'seconds',round(time.monotonic()-t,1))
