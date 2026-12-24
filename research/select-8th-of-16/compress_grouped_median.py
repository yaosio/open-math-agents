"""Candidate grouped proof graph, with exact relation maps stored.
Independent verify_grouped_graph.py checks every group and chronology."""
import json,gzip,sys,time,collections
from group_branch_coverage import candidate,cover
from pullback_branch_cuts import lift,refs
# Reuse the combined-cut transformation from profile, excluding driver.
s=open('profile_full_pullback.py').read()
exec(s[s.index('import os'):s.index('t=time.monotonic();N=')])
t=time.monotonic();G=json.load(gzip.open(sys.argv[1],'rt'));N={(s,i):R for s,i,R in G['nodes']}
counts=collections.Counter()
# candidate() returns ref key rather than original reference; recover
# the reference directly from source move (including a lifted one).
for s,i,R in G['nodes']:
 if R['rule'][0]!='branch':continue
 P=tuple(R['P']);k=R['k'];b=R['b'];ms=R['rule'][1];reps=[tuple(m[1:3])for m in ms]
 cs=[];rem=(1<<len(ms))-1;groups=[];fallback=[]
 for j,m in enumerate(ms):
  if not rem>>j&1:continue
  a=try_lift(P,k,b,m,N)
  opts=[]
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
 # Keep N's original data for all earlier references; only branch rule
 # changes and reference target size/rank is unchanged.
 R['rule']=['grouped',groups,fallback]
 if counts['branches']%2000==0:print(counts,'sec',round(time.monotonic()-t,1),flush=True)
def refs2(R):
 if R['rule'][0]=='grouped':return [g[-2]for g in R['rule'][1]]+[m[-1]for m in R['rule'][2]]
 return refs(R)
need=set();todo=[tuple(G['root'])]
while todo:
 key=todo.pop()
 if key in need:continue
 need.add(key);todo.extend(tuple(r[1:])for r in refs2(N[key])if r[0]=='node')
print('nodes',len(N),'->',len(need),counts,'sec',time.monotonic()-t,flush=True)
G['nodes']=[x for x in G['nodes']if tuple(x[:2])in need]
with gzip.open(sys.argv[2],'wt',compresslevel=3)as f:json.dump(G,f,separators=(',',':'))
