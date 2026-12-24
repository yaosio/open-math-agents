"""Re-evaluate the coverage of every retained group after global
dominance strengthens its target. Greedy set cover may remove whole
groups and their proof references. Every new representative is checked
again by the independent grouped verifier."""
import sys,gzip,json,time,collections,os
os.environ['SELECTION_NORMAL_CACHE']='1'
from projection_bound import below,bits,induced
from disk_oracle import normalize
from pullback_branch_cuts import cut,eligible,refs
s=open('verify_unconditional_root.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
def refs2(R):
 if R['rule'][0]=='grouped':
  assert not R['rule'][2];return [g[-2]for g in R['rule'][1]]
 return refs(R)
uses=collections.Counter()
for mode,obj in stream_items(sys.argv[1]):
 if mode=='node':
  for r in refs2(obj[2]):
   if r[0]=='node':uses[tuple(r[1:])]+=1
def weight(r):
 if r[0]=='base':return 1.0
 return 1.0+2.0/uses[tuple(r[1:])]
print('weighted group target frequencies',len(uses),flush=True)
def refmeta(r,N):
 if r[0]=='base':return normalize(tuple(r[2]),r[3])[0],normalize(tuple(r[2]),r[3])[1],r[4]
 return N[tuple(r[1:])]
def regroup(R,N):
 P=tuple(R['P']);k=R['k'];b=R['b'];gs,fb=R['rule'][1:];assert not fb
 reps=[tuple(x)for g in gs for x in g[-1]];assert len(reps)==len(set(reps))
 masks=[]
 for D,U,c,rev,f,r,ps in gs:
  S,j,X,Y,cc,Q=cut(P,D,U,k);assert c==cc
  T,h,v=refmeta(r,N)
  assert len(T)==len(Q)and h==(len(Q)+1-j if rev else j)and v>=b-c
  em={x:i for i,x in enumerate(bits(S))}
  M=0
  for i,(x,y)in enumerate(reps):
   if S>>x&1 and S>>y&1:
    u,w=f[em[x]],f[em[y]]
    if T[u]>>w&1 or T[w]>>u&1:M|=1<<i
   elif eligible(x,y,D,U,S,X,Y):M|=1<<i
  masks.append(M)
 full=(1<<len(reps))-1
 # Remove dominated optional groups greedily in order of cost.
 selected=set(range(len(gs)))
 # Greedy cover for a reasonably small starting upper bound.
 rem=full;sel=[]
 while rem:
  j=max(selected,key=lambda i:((masks[i]&rem).bit_count()/weight(gs[i][-2]),-i))
  assert masks[j]&rem;rem&=~masks[j];sel.append(j)
 # Backward deletion makes the selected cover irredundant.
 for j in sorted(sel,key=lambda x:weight(gs[x][-2]),reverse=True):
  union=0
  for i in sel:
   if i!=j:union|=masks[i]
  if union==full:sel.remove(j)
 # Essential groups forced by unique coverage in the full candidate set.
 coverers=[tuple(i for i,M in enumerate(masks)if M>>r&1)for r in range(len(reps))]
 forced={a[0]for a in coverers if len(a)==1}
 R0=full
 for i in forced:R0&=~masks[i]
 best=sel[:];best_cost=(len(best),sum(weight(gs[i][-2])for i in best))
 visits=0;seen={}
 def search(rem,chosen,cost):
  nonlocal best,best_cost,visits
  visits+=1
  if visits>600:return
  if not rem:
   v=(len(chosen),cost)
   if v<best_cost:best=chosen[:];best_cost=v
   return
  if len(chosen)>=best_cost[0]:return
  prev=seen.get(rem)
  if prev is not None and prev<=(len(chosen),cost):return
  seen[rem]=(len(chosen),cost)
  mc=max((M&rem).bit_count()for M in masks)
  if len(chosen)+(rem.bit_count()+mc-1)//mc>best_cost[0]:return
  r=min(bits(rem),key=lambda x:len(coverers[x]))
  for j in sorted(coverers[r],key=lambda j:(-(masks[j]&rem).bit_count(),weight(gs[j][-2]),j)):
   search(rem&~masks[j],chosen+[j],cost+weight(gs[j][-2]))
 if R0 and len(forced)<len(best):
  search(R0,sorted(forced),sum(weight(gs[j][-2])for j in forced))
 elif not R0:best=sorted(forced)
 counts['search visits']+=visits
 counts['capped parents']+=int(visits>600)
 rem=full;ng=[]
 for j in best:
  M=masks[j]&rem
  if not M:continue
  rem&=~M;ng.append(gs[j][:-1]+[[reps[i]for i in bits(M)]])
 assert rem==0
 counts['old groups']+=len(gs);counts['new groups']+=len(ng);counts['branches']+=1
 return dict(R,rule=['grouped',ng,[]])
t=time.monotonic();N={};deps={};counts=collections.Counter();root=None
stage=sys.argv[2]+'.stage.gz'
with gzip.open(stage,'wt',compresslevel=3)as out:
 for mode,obj in stream_items(sys.argv[1]):
  if mode=='root':root=tuple(obj);continue
  if mode!='node':continue
  sid,i,R=obj;key=(sid,i);P,k=normalize(tuple(R['P']),R['k'])
  if R['rule'][0]=='grouped':R=regroup(R,N)
  deps[key]=tuple(set(tuple(r[1:]) for r in refs2(R)if r[0]=='node'))
  N[key]=(P,k,R['b']+1)
  out.write(json.dumps([sid,i,R],separators=(',',':'))+'\n')
  if len(N)%20000==0:print('processed',len(N),counts,'sec',round(time.monotonic()-t,1),flush=True)
need=set();todo=[root]
while todo:
 key=todo.pop()
 if key in need:continue
 need.add(key);todo.extend(deps[key])
print('reachable',len(N),'->',len(need),counts,'sec',time.monotonic()-t,flush=True)
del N,deps
used={}
with gzip.open(sys.argv[2],'wt',compresslevel=5)as out,gzip.open(stage,'rt')as f:
 out.write('{"root":'+json.dumps(root,separators=(',',':'))+',"nodes":[');n=0;kept=collections.Counter()
 for l in f:
  sid,i,R=json.loads(l)
  if (sid,i)not in need:continue
  for r in refs2(R):
   if r[0]=='base':
    _,tag,P,k,w=r;key=(tag,tuple(P),k);used[key]=max(used.get(key,-99),w)
  kept[R['rule'][0]]+=1
  if R['rule'][0]=='grouped':kept['groups']+=len(R['rule'][1])
  out.write((','if n else '')+l.rstrip());n+=1
 assert n==len(need)
 out.write('],"base":'+json.dumps([[tag,P,k,w]for (tag,P,k),w in used.items()],separators=(',',':'))+'}')
print('regrouped candidate',n,'nodes',len(used),'bases',kept,'sec',time.monotonic()-t,flush=True)
