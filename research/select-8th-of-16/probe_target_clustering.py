"""Try reordering independent whole-parent groups to maximize target
record reuse within 1024-lane batches. This is a measured cost proxy,
not a proof, because all reordered certificate data still needs checks."""
import collections,sys,json,gzip,time,random
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
idx=json.load(open('global-exact-index.json'));baseids={(tag,tuple(P),kk):i for tag,P,kk,v,i in idx['bases']};nodeids={(s,i):id for s,i,id in idx['nodes']}
direct=set(map(tuple,json.load(open('direct-auto-coverage-keys.json'))))
lists=[[],[]];freq=collections.Counter()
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
 lists[(sid,i)not in direct].append((nodeids[sid,i],refs))
 freq.update(set(refs))
def cost(xs):
 B=collections.Counter();tot=collections.Counter()
 for pid,refs in xs:
  if sum(B.values())+len(refs)>1024:
   # duplicate last lane padding changes run counts, omit it for proxy
   tot['batches']+=1;tot['distinct']+=len(B);tot['runs']+=sum(v.bit_count()for v in B.values());B.clear()
  B.update(refs)
 if B:tot['batches']+=1;tot['distinct']+=len(B);tot['runs']+=sum(v.bit_count()for v in B.values())
 return tot
def hash64(x,a):
 # Mix a bounded natural ID, no cryptography needed.
 x=(x+a)&((1<<64)-1);x=(x^(x>>30))*0xbf58476d1ce4e5b9&((1<<64)-1);x=(x^(x>>27))*0x94d049bb133111eb&((1<<64)-1)
 return x^(x>>31)
rnd=random.Random(76);seeds=[rnd.getrandbits(64)for _ in range(6)]
for cohort,ls in enumerate(lists):
 print('cohort',cohort,'parents',len(ls),'baseline',cost(ls),flush=True)
 orders={}
 orders['min']=sorted(ls,key=lambda x:(min(x[1]),max(x[1]),x[0]))
 orders['max']=sorted(ls,key=lambda x:(max(x[1]),min(x[1]),x[0]))
 orders['popular']=sorted(ls,key=lambda x:tuple(sorted(set(x[1]),key=lambda q:(-freq[q],q))[:4]))
 orders['median']=sorted(ls,key=lambda x:sorted(x[1])[len(x[1])//2])
 for seed in seeds[:4]:
  orders['minhash'+str(seed)]=sorted(ls,key=lambda x:min(hash64(q,seed)for q in x[1]))
 for name,xs in orders.items():
  print(name,cost(xs),flush=True)
 best=min(orders,key=lambda nm:cost(orders[nm])['runs'])
 print('best',best,cost(orders[best]),flush=True)
 json.dump([x[0]for x in orders[best]],open(f'target-cluster-order-{cohort}.json','w'),separators=(',',':'))
