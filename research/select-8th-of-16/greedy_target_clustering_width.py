"""Whole-parent target-set clustering. Measured target record reuse only."""
import collections,sys,json,gzip,time,heapq
N=int(sys.argv[1])if len(sys.argv)>1 else 1024
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
idx=json.load(open('global-exact-index.json'));baseids={(tag,tuple(P),kk):i for tag,P,kk,v,i in idx['bases']};nodeids={(s,i):id for s,i,id in idx['nodes']}
direct=set(map(tuple,json.load(open('direct-auto-coverage-keys.json'))))
lists=[{},{}];freq=collections.Counter()
for typ,obj in stream_items('root-topological-exact-cover.json.gz'):
 if typ!='node':continue
 sid,i,r=obj;tag,*w=r['rule']
 if tag!='grouped' or any(g[2]for g in w[0]):continue
 refs=[]
 for g in w[0]:
  rr=g[5]
  if rr[0]=='node':q=nodeids[tuple(rr[1:])]
  else:_,tag,T,k,v=rr;q=baseids[tag,tuple(T),k]
  refs.append(q)
 lists[(sid,i)not in direct][nodeids[sid,i]]=refs
 freq.update(set(refs))
for cohort,M in enumerate(lists):
 t=time.monotonic();inv=collections.defaultdict(list);unique={p:set(rs)for p,rs in M.items()}
 for p,qs in unique.items():
  for q in qs:inv[q].append(p)
 order=sorted(M,key=lambda p:tuple(sorted(unique[p],key=lambda q:(-freq[q],q))[:4]))
 left=set(M);seed=0;batches=[];total=collections.Counter();small=[(len(rs),p)for p,rs in M.items()];heapq.heapify(small)
 while left:
  while order[seed]not in left:seed+=1
  p=order[seed];batch=[];count=0;refs=collections.Counter();seen=set();scores={};heap=[]
  def add(p):
   global count
   left.remove(p);batch.append(p);count+=len(M[p]);refs.update(M[p])
   for q in unique[p]-seen:
    seen.add(q)
    for a in inv[q]:
     if a in left:
      score=scores[a]=scores.get(a,0)+1
      # Maximize fraction of target set already present; tie by absolute reuse.
      heapq.heappush(heap,(-score/len(unique[a]),-score,a))
  add(p)
  while count<N:
   pick=None
   while heap:
    _,neg,a=heapq.heappop(heap)
    if a in left and scores[a]==-neg and count+len(M[a])<=N:
     pick=a;break
   if pick is None:
    # Fill from popular order if possible, but do not scan far.
    k=seed
    while k<len(order)and k<seed+100:
     a=order[k];k+=1
     if a in left and count+len(M[a])<=N:pick=a;break
   if pick is None:
    while small and small[0][1]not in left:heapq.heappop(small)
    if small and count+small[0][0]<=N:pick=small[0][1]
   if pick is None:break
   add(pick)
  batches.append(sorted(batch));total.update({'batches':1,'distinct':len(refs),'runs':sum(v.bit_count()for v in refs.values()),'groups':count})
  if len(batches)%100==0:print('cohort',cohort,'batch',len(batches),total,'secs',round(time.monotonic()-t,1),flush=True)
 print('GREEDY',cohort,total,'secs',round(time.monotonic()-t,1),flush=True)
 json.dump(batches,open(f'target-greedy-filled-{N}-batches-{cohort}.json','w'),separators=(',',':'))
