"""Census constant-buffer forced leaves without a core. Exact within this
attachment scheme: if a singleton has all its compatible colors in a
single other orbit, that orbit's chosen color must be in their intersection.
A conflict requires core intervention (variable buffer in one leaf or a
parent, or a contact from variable core)."""
import sys,json,time,itertools,tempfile,subprocess
import numpy as np
from collections import defaultdict,Counter
from db_reservoir_domains import domains

def census(n,k,r,lo):
 W,B,O,oid,D,*_=domains(n,k,r,lo);L=k**n;m=k**(n-1);R=len(O);B=[tuple(map(int,z))for z in B];ix={z:i for i,z in enumerate(B)};nb=len(B)
 ids=np.full((R,nb),-1,np.int32);owners=[];colors=[];groups=[]
 for o,row in enumerate(D):
  a=[]
  for d in row:c=len(owners);owners.append(o);colors.append(d);ids[o,d]=c;a.append(c)
  groups.append(a)
 owners=np.array(owners,np.int32);colors=np.array(colors,np.int32);C=len(owners)
 shift=np.full((nb,k,k),-1,np.int32)
 for i,z in enumerate(B):
  for a in range(k):
   for b in range(k):
    t=list(z);t[a]+=1;t[b]-=1
    if t[b]>=0:shift[i,a,b]=ix[tuple(t)]
 cc=np.full(L,-1,np.int32)
 with tempfile.TemporaryDirectory(dir='/tmp')as tmp:
  f=tmp+'/in';g=tmp+'/out'
  with open(f,'wb')as h:
   for a in [[L,k,m,R,nb,C],oid,cc,cc,owners,ids,shift]:np.asarray(a,np.int32).tofile(h)
  subprocess.run(['./db_color_contacts',f,g],check=True);E=np.fromfile(g,np.int32).reshape(-1,4)
 forced=np.array([len(D[owners[c]])==1 for c in range(C)],np.bool_)
 edges=defaultdict(lambda:defaultdict(set))
 for a,b in E[forced[E[:,0]]|forced[E[:,1]],:2]:
  if forced[a]:edges[int(owners[a])][int(owners[b])].add(int(colors[b]))
  if forced[b]:edges[int(owners[b])][int(owners[a])].add(int(colors[a]))
 lonely=[];single=defaultdict(list);degree=Counter();details={}
 for o,row in enumerate(D):
  if len(row)!=1:continue
  adj=edges[o];degree[len(adj)]+=1
  if not adj:lonely.append(o)
  elif len(adj)==1:
   j,ds=next(iter(adj.items()));single[j].append((o,ds))
 conflicts=[]
 for j,row in single.items():
  inter=set.intersection(*(a for o,a in row))
  if not inter:
   bad=[]
   for (o,a),(p,b) in itertools.combinations(row,2):
    if not a&b:bad.append((o,p))
   conflicts.append({'parent':j,'leaves':[o for o,a in row],'pair_conflicts':bad,'domains':{o:sorted(a)for o,a in row}})
 print(n,k,'forced',sum(len(x)==1 for x in D),'neighbor count',sorted(degree.items()),'isolated',lonely,'single-parent groups',len(single),'conflicting groups',len(conflicts),flush=True)
 for x in conflicts:print(x,flush=True)
 def typ(o):
  w=list(map(int,W[min(O[o])]))
  p=[(w[-1]-w[0]-1)%k]+[(a-b)%k for a,b in zip(w,w[1:])]
  return ''.join(map(str,min(p[i:]+p[:i]for i in range(n))))
 for x in conflicts:print('types',typ(x['parent']),[typ(o)for o in x['leaves']],flush=True)
 json.dump({'isolated':lonely,'conflicts':conflicts,'types':{o:typ(o)for o in lonely+list({j for x in conflicts for j in [x['parent']]+x['leaves']})}},open(f'dbforced-leaves-{n}-{k}.json','w'))
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):census(n,5,5,[0,2])
