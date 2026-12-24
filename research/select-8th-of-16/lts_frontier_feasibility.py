"""Planning-only screen for short explicit reduction hypotheses.
No claim that these semantic bundles satisfy LTS lint or are efficient.
A frontier holds claims that a reduction would assume. Track how large
it becomes when discharging the exact ordinary DAG in reverse.
A 2000-char hypothesis might encode around 30-40 concrete 16-key
states, depending on statement syntax; max160 is optimistic for 4.
"""
import heapq,collections,time
f=open('forcing-dependency-graph.txt');n,root=map(int,next(f).split());A=[]
for l in f:
 z=list(map(int,l.split()));sid,i,g,d=z[:4];assert len(z)==d+4;A.append((max(1,g),tuple(z[4:])))
assert len(A)==n
front={root};heap=[-root];done=set();groups=0;peaks=0
thresholds=[10,100,250,500,1000,2000,5000,10000,20000,50000,100000]
j=0
while heap and j<len(thresholds):
 v=-heapq.heappop(heap)
 if v not in front:continue
 front.remove(v);done.add(v);g,ds=A[v];groups+=g
 for d in ds:
  if d not in done and d not in front:front.add(d);heapq.heappush(heap,-d)
 peaks=max(peaks,len(front))
 while j<len(thresholds)and groups>=thresholds[j]:
  print('group budget',thresholds[j],'actual groups+other',groups,'nodes',len(done),'frontier',len(front),'peak',peaks);j+=1
# More flexible greedy truncation: process nodes with smaller frontier
# growth and favor later IDs. At most 4 groups each of 40 hypotheses
# may be specified with an optimistic packed representation.
def cut(seeds,maxg=2000,maxf=160):
 front=set(seeds);done=set();g=0
 while front:
  def growth(v):return len(set(A[v][1])-front-done)-1
  v=min(front,key=lambda v:(growth(v),-v))
  a,b=A[v];delta=growth(v)
  if len(front)+delta>maxf or g+a>maxg:return done,front,g
  front.remove(v);done.add(v);front.update(d for d in b if d not in done)
  g+=a
 return done,front,g
for G in [500,1000,2000,5000]:
 d,f,g=cut([root],G,160)
 print('greedy root limit',G,'processed',len(d),'groups+other',g,'frontier',len(f))
# Sample actual pointer-sharing blow-up in first several levels. Count
# repeated assumptions, do not conflate with unique graph nodes.
q=collections.deque([(0,(root,))]);seen=set();counts=collections.Counter();covered=set();steps=0
while q and steps<150:
 lev,seeds=q.popleft();d,f,g=cut(seeds,1000,160)
 steps+=1;counts[lev,'steps']+=1;counts[lev,'groups']+=g;counts[lev,'frontier']+=len(f);covered.update(d)
 if not d:counts[lev,'stalled']+=1;continue
 fs=sorted(f,reverse=True)
 for i in range(0,len(fs),40):
  a=tuple(fs[i:i+40]);q.append((lev+1,a));seen.add(a)
for lev in sorted(set(x[0]for x in counts)):
 print('pilot level',lev,{k:counts[lev,k]for k in ['steps','groups','frontier','stalled']})
print('pilot processed steps',steps,'unique bundles',len(seen),'unique graph nodes covered',len(covered),'remaining queue',len(q))
