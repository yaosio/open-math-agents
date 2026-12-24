"""Whole-graph maximal-state compression. Unlike chronological
dominance this may select a later proof of a stronger poset.
Every dependency is rebuilt in topological order; if a substitution
would introduce a cycle, the original acyclic proof is used instead.
"""
import sys,json,gzip,subprocess,collections,time
from known_quick import normalize
t=time.monotonic()
src,out=sys.argv[1:3]
with gzip.open(src,'rt')as f:G=json.load(f)
A={i:r for sid,i,r in G['nodes']};assert all(sid==0 for sid,_,_ in G['nodes'])
B={-1-i:['base',tag,P,k,v]for i,(tag,P,k,v)in enumerate(G['base'])}
def info(i):
 if i<0:_,tag,P,k,v=B[i]
 else:r=A[i];P,k,v=r['P'],r['k'],r['b']+1
 return (*normalize(tuple(P),k),v)
inp=out+'.dom-input'
with open(inp,'w')as f:
 for i in list(A)+list(B):
  P,k,v=info(i);print(i,len(P),k,v,*P,file=f)
with open(inp)as f,open(out+'.dom-map','w')as o,open(out+'.dom-log','w')as l:
 subprocess.run(['./dominance_prune2','1000'],stdin=f,stdout=o,stderr=l,check=True)
drop={}
for line in open(out+'.dom-map'):
 a=line.split()
 if a[0]!='DROP':continue
 i,j=int(a[1]),int(a[3]);P,k,v=info(i);Q,h,w=info(j);p=list(map(int,a[4:]));assert h==k and w>=v and sorted(p)==list(range(len(P))) and all(not(P[x]>>y&1)or Q[p[x]]>>p[y]&1 for x in range(len(P))for y in range(len(P)))
 if i>=0:drop[i]=j
print('global dominated proof states',len(drop),'of',len(A),'sec',round(time.monotonic()-t,1),flush=True)
nodes=[];memo={};active=set();cycles=0;usedB={}
def getbase(r):
 key=(r[1],tuple(r[2]),r[3]);usedB[key]=max(r[4],usedB.get(key,0));return r
def ref(r,safe):
 global cycles
 if r[0]=='base':return getbase(r)
 i=r[2]
 if not safe and i in drop:
  j=drop[i]
  if j<0:return getbase(B[j])
  if (j,False) not in active:return prove(j,False)
  cycles+=1
 if (i,safe) in active:
  assert not safe
  cycles+=1;return prove(i,True)
 return prove(i,safe)
def prove(i,safe):
 I=(i,safe)
 if I in memo:return memo[I]
 assert I not in active;active.add(I)
 try:
  r=A[i];tag,*a=r['rule']
  if tag=='ref':w=[tag,ref(a[0],safe)]
  elif tag=='project':w=[tag,*a[:3],ref(a[3],safe)]
  elif tag=='opening':w=[tag,a[0],ref(a[1],safe)]
  elif tag=='branch':w=[tag,[m[:-1]+[ref(m[-1],safe)]for m in a[0]]]
  else:w=r['rule']
  q=['node',0,len(nodes)];nodes.append([0,len(nodes),dict(r,rule=w)]);memo[I]=q
  return q
 finally:active.remove(I)
root=prove(G['root'][1],False)
with gzip.open(out,'wt')as f:json.dump(dict(root=root[1:],nodes=nodes,base=[[tag,P,k,v]for (tag,P,k),v in usedB.items()]),f,separators=(',',':'))
print('GLOBAL COMPRESSION',len(A),'->',len(nodes),'nodes',len(G['base']),'->',len(usedB),'base claims; cycles safely expanded',cycles,'seconds',time.monotonic()-t)
