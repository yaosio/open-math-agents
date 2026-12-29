"""Count necessary surviving category edits with two removals and three additions.
Bitsets index all valid deletion pairs. Only capacity rows touched by all three adds
can impose a new constraint beyond pair-level intersections.
"""
from two_center_capacity_prune import *
from itertools import combinations
import random
cycles=[set(q) for q in json.load(open("/tmp/a373-local-atlas-clauses.json"))]
print("complete local threshold clauses",len(cycles),flush=True)
def prune2(keep):
 start=time.monotonic();B=set(keep);O=set(xs)-B
 last={max(y for y in ss if y in B) for ss in cat_slots.values() if any(y in B for y in ss)}
 rem=list(combinations(sorted(last),2))
 for ss in cat_slots.values():
  p=[y for y in ss if y in B]
  if len(p)==2:rem.append(tuple(p))
 allmask=(1<<len(rem))-1
 rb={r:0 for r in B}
 for i,(a,c) in enumerate(rem):
  rb[a]|=1<<i;rb[c]|=1<<i
 def hit(q):
  m=0
  for x in q&mB:m|=rb[x]
  return m
 mB=B
 un={x:allmask for x in O};bi={};tri={}
 for q in cycles:
  out=tuple(sorted(q-B));k=len(out)
  if k==0:raise AssertionError('valid base contains odd cycle')
  if k>3:continue
  r=hit(q)
  if k==1:un[out[0]]&=r
  elif k==2:bi[out]=bi.get(out,allmask)&r
  else:tri[out]=tri.get(out,allmask)&r
 for x in O:
  if pred.get(x) in B:un[x]&=~rb[pred[x]]
 # Capacity row threshold cache using NumPy on all removal pairs.
 selected=np.array([int(x in B) for x in xs]);slack=b-A@selected
 ri=np.array([ix[r] for r,s in rem]);rj=np.array([ix[s] for r,s in rem])
 active=[];by_slot=defaultdict(dict);glob=allmask;pair_rows=0
 for i in range(A.shape[0]):
  row=A.getrow(i)
  out=[(xs[j],int(v)) for j,v in zip(row.indices,row.data) if xs[j] in O]
  s=int(slack[i])
  if not out and s>=0:continue
  if out and s>=3*max(v for x,v in out):continue
  rr=np.zeros(len(xs),dtype=np.int16);rr[row.indices]=row.data
  rv=rr[ri]+rr[rj]
  def threshold(k,rv=rv,cache={}):
   # cache must be separate for each active row; reset below.
   if k<=0:return allmask
   if k not in cache:cache[k]=int.from_bytes(np.packbits(rv>=k,bitorder='little').tobytes(),'little')
   return cache[k]
  # Avoid shared default cache from function definition in loop.
  threshold.__defaults__=(rv,{})
  rid=len(active);active.append((s,threshold))
  if s<0:glob&=threshold(-s)
  for x,v in out:
   by_slot[x][rid]=v
   if v>s:un[x]&=threshold(v-s)
  for (x,a),(y,c) in combinations(out,2):
   if a+c>s:
    p=tuple(sorted((x,y)));bi[p]=bi.get(p,allmask)&threshold(a+c-s);pair_rows+=1
 print('two-deletion pairs',len(rem),'outside slots',len(O),'active capacity rows',len(active),'pair restrictions',len(bi),'prep',round(time.monotonic()-start,3),flush=True)
 # Precompute allowed masks for each addition pair after all one- and two-add restrictions.
 nonzero={};neigh=defaultdict(set)
 for x,y in combinations(sorted(O),2):
  m=un[x]&un[y]&bi.get((x,y),allmask)&glob
  if m:nonzero[x,y]=m;neigh[x].add(y);neigh[y].add(x)
 raw=len(rem)*len(O)*(len(O)-1)*(len(O)-2)//6
 rng=random.Random(29);sample=[None]*16;ntrip=0;nbase=0;nfull=0;possible=0;single_union=defaultdict(int);pair_union=defaultdict(int);r_union=0
 opts=sorted(O);t=time.monotonic()
 for (x,y),xy in nonzero.items():
  for w in neigh[x]&neigh[y]:
   if w<=y:continue
   m=xy&nonzero[x,w]&nonzero[y,w]&tri.get((x,y,w),allmask)
   if not m:continue
   # All added slots with a predecessor external require that predecessor present.
   ss={x,y,w}
   if any(pred.get(v) in O and pred.get(v) not in ss for v in ss):continue
   ntrip+=1;nbase+=m.bit_count()
   X,Y,W=by_slot[x],by_slot[y],by_slot[w]
   if len(X)>len(Y):X,Y=Y,X
   if len(X)>len(W):X,W=W,X
   for k,a in X.items():
    if k in Y and k in W:
     s,threshold=active[k]
     if a+Y[k]+W[k]>s:m&=threshold(a+Y[k]+W[k]-s)
     if not m:break
   if m:
    possible+=1;cnt=m.bit_count();nfull+=cnt;r_union|=m
    # Weighted reservoir: each surviving triple has cnt deletion choices.
    for i in range(len(sample)):
     if rng.randrange(nfull)<cnt:
      rank=rng.randrange(cnt);v=m
      for _ in range(rank):v&=v-1
      remidx=(v&-v).bit_length()-1
      sample[i]=dict(add=[x,y,w],remove=list(rem[remidx]))
    for v in (x,y,w):single_union[v]|=m
    for v in [(x,y),(x,w),(y,w)]:pair_union[v]|=m
 print('raw edits',raw,'-> pair+parity',nbase,'-> all capacity',nfull,'surviving triples',possible,'of',ntrip,'scan seconds',round(time.monotonic()-t,3),flush=True)
 print('active addition slots',len(single_union),'active addition pairs',len(pair_union),'active deletion pairs',r_union.bit_count(),flush=True)
 Path('/tmp/a373-prune2-atlas-unions.json').write_text(json.dumps(dict(rem=rem,single={x:hex(m) for x,m in single_union.items()},pair={f'{x},{y}':hex(m) for (x,y),m in pair_union.items()},union=hex(r_union))))
 Path('/tmp/a373-atlas2-sample.json').write_text(json.dumps(sample,indent=2));return nfull
if __name__=='__main__':
 manifest=json.load(open(str(base)+'.seedgroups.json'))
 print('case',manifest[0]['case'],manifest[0]['name'],flush=True)
 prune2(manifest[0]['base'])
