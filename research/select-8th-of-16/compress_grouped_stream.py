"""Streaming grouped compression, preserving all prior nodes required
by selected groups and validated explicit relation maps. The first pass
is a candidate builder; independent replay is mandatory."""
import json,gzip,sys,time,collections,os
os.environ['SELECTION_NORMAL_CACHE']='1'
from group_branch_coverage import candidate,cover
from pullback_branch_cuts import refs
s=open('profile_full_pullback.py').read()
exec(s[s.index('import os'):s.index('t=time.monotonic();N=')])
def refs2(R):
 if R['rule'][0]=='grouped':return [g[-2]for g in R['rule'][1]]+[m[-1]for m in R['rule'][2]]
 return refs(R)
def transform(R,N):
 if R['rule'][0]!='branch':return R
 P=tuple(R['P']);k=R['k'];b=R['b'];ms=R['rule'][1];reps=[tuple(m[1:3])for m in ms]
 rem=(1<<len(ms))-1;groups=[];fallback=[]
 for j,m in enumerate(ms):
  if not rem>>j&1:continue
  a=try_lift(P,k,b,m,N);opts=[]
  if a:
   C=candidate(P,k,b,a,N)
   if C:
    M=cover(C,reps)&rem
    if M>>j&1:opts.append((M,C,a[-1],True))
  C=candidate(P,k,b,m,N)
  if C:
   M=cover(C,reps)&rem
   if M>>j&1:opts.append((M,C,m[-1],False))
  if not opts:
   fallback.append(m);rem^=1<<j;counts['fallback']+=1;continue
  M,C,r,lifted=max(opts,key=lambda a:(a[0].bit_count(),a[3]))
  D,U,c,S,X,Y,T,f,rev,_,v=C
  groups.append([D,U,c,rev,f,r,[reps[x]for x in bits(M)]])
  counts['lifted groups']+=lifted;rem^=M
 assert rem==0
 counts['old query rows']+=len(ms);counts['groups']+=len(groups);counts['branches']+=1
 return dict(R,rule=['grouped',groups,fallback])
t=time.monotonic();N={};counts=collections.Counter();deps={};root=None;path=sys.argv[2]+'.stage.gz'
with gzip.open(path,'wt',compresslevel=3)as f:
 for mode,obj in stream_items(sys.argv[1]):
  if mode=='root':root=tuple(obj);continue
  if mode!='node':continue
  sid,i,R=obj;key=(sid,i);new=transform(R,N)
  rr=refs2(new);deps[key]=tuple(set(tuple(r[1:])for r in rr if r[0]=='node'))
  f.write(json.dumps([sid,i,new],separators=(',',':'))+'\n')
  N[key]={'P':tuple(R['P']),'k':R['k'],'b':R['b'],'rule':R['rule'] if R['rule'][0]!='branch' else ['branch']}
  if len(N)%20000==0:
   print('processed',len(N),counts,'sec',round(time.monotonic()-t,1),flush=True)
   below.cache_clear()
assert root in N
need=set();todo=[root]
while todo:
 key=todo.pop()
 if key in need:continue
 need.add(key);todo.extend(deps[key])
print('reachable nodes',len(N),'->',len(need),'grouping overall',counts,'sec',time.monotonic()-t,flush=True)
del N,deps
usedbases={}
with gzip.open(sys.argv[2],'wt',compresslevel=5)as out,gzip.open(path,'rt')as f:
 out.write('{"root":'+json.dumps(root,separators=(',',':'))+',"nodes":[')
 n=0;kept=collections.Counter()
 for l in f:
  sid,i,R=json.loads(l)
  if (sid,i)not in need:continue
  for r in refs2(R):
   if r[0]=='base':
    _,tag,P,k,w=r;key=(tag,tuple(P),k);usedbases[key]=max(usedbases.get(key,-99),w)
  kept[R['rule'][0]]+=1
  if R['rule'][0]=='grouped':kept['groups']+=len(R['rule'][1]);kept['fallback']+=len(R['rule'][2])
  out.write((','if n else '')+l.rstrip());n+=1
 assert n==len(need)
 out.write('],"base":'+json.dumps([[tag,P,k,w]for (tag,P,k),w in usedbases.items()],separators=(',',':'))+'}')
print('candidate compressed',n,'nodes',len(usedbases),'bases',kept,'sec',time.monotonic()-t,flush=True)
