"""Global dominance compression of the independently checked grouped
DAG. Every substituted permutation is explicitly checked and composed.
Rebuild chronology with an acyclic fallback, then independently replay."""
import gzip,json,sys,time,subprocess,collections
from disk_oracle import normalize
from projection_bound import bits,below
t=time.monotonic();src,out=sys.argv[1:3]
G=json.load(gzip.open(src,'rt'));A={i:R for i,(_,_,R)in enumerate(G['nodes'])};ID={(s,j):i for i,(s,j,_)in enumerate(G['nodes'])}
B={-1-i:['base',tag,P,k,v]for i,(tag,P,k,v)in enumerate(G['base'])}
baseId={(r[1],tuple(r[2]),r[3]):i for i,r in B.items()}
def info(i):
 if i<0:_,_,P,k,v=B[i]
 else:R=A[i];P,k,v=R['P'],R['k'],R['b']+1
 P,k=normalize(tuple(P),k)
 return P,k,v
with open(out+'.dom-input','w')as f:
 for i in list(A)+list(B):
  P,k,v=info(i);print(i,len(P),k,v,*P,file=f)
with open(out+'.dom-input')as f,open(out+'.dom-map','w')as o,open(out+'.dom-log','w')as l:
 subprocess.run([sys.argv[3] if len(sys.argv)>3 else './dominance_prune2','1000'],stdin=f,stdout=o,stderr=l,check=True)
drop={}
for line in open(out+'.dom-map'):
 a=line.split()
 if a[0]!='DROP':continue
 i,j=int(a[1]),int(a[3]);P,k,v=info(i);Q,h,w=info(j);rev=bool(int(a[4]));p=list(map(int,a[5:]));P=below(P) if rev else P;assert not rev or k*2==len(P)+1
 assert h==k and w>=v and sorted(p)==list(range(len(P))) and all(Q[p[x]]>>p[y]&1 for x,row in enumerate(P)for y in bits(row))
 if i>=0:drop[i]=(j,p,rev)
print('global dominated claims',len(drop),'of',len(A),'sec',time.monotonic()-t,flush=True)
nodes=[];memo={};active=set();cycles=0;usedB={}
def getbase(r):
 key=(r[1],tuple(r[2]),r[3]);usedB[key]=max(r[4],usedB.get(key,0));return r
def ref(r,safe):
 global cycles
 if r[0]=='base':return getbase(r),None
 i=ID[tuple(r[1:])]
 if not safe and i in drop:
  j,p,rev=drop[i]
  if j<0:return getbase(B[j]),(p,rev)
  if (j,False)not in active:return prove(j,False),(p,rev)
  cycles+=1
 if (i,safe)in active:
  assert not safe;cycles+=1;return prove(i,True),None
 return prove(i,safe),None
def prove(i,safe):
 I=i,safe
 if I in memo:return memo[I]
 assert I not in active;active.add(I)
 try:
  r=A[i];tag,*a=r['rule']
  if tag in ('ref','adjacent-median'):w=[tag,ref(a[0],safe)[0]]
  elif tag=='project':w=[tag,*a[:3],ref(a[3],safe)[0]]
  elif tag=='opening':w=[tag,a[0],ref(a[1],safe)[0]]
  elif tag=='grouped':
   gs=[]
   for D,U,c,rev,f,rr,ps in a[0]:
    nr,res=ref(rr,safe)
    if res is not None:
     p,rrev=res;f=[p[x]for x in f];rev=bool(rev)^rrev
    gs.append([D,U,c,rev,f,nr,ps])
   assert not a[1];w=[tag,gs,[]]
  else:w=r['rule']
  q=['node',0,len(nodes)];nodes.append([0,len(nodes),dict(r,rule=w)]);memo[I]=q
  return q
 finally:active.remove(I)
root=prove(ID[tuple(G['root'])],False)
with gzip.open(out,'wt',compresslevel=5)as f:
 json.dump(dict(root=root[1:],nodes=nodes,base=[[tag,P,k,v]for(tag,P,k),v in usedB.items()]),f,separators=(',',':'))
print('GLOBAL GROUPED COMPRESSION',len(A),'->',len(nodes),'nodes',len(G['base']),'->',len(usedB),'bases; cycles safely expanded',cycles,'seconds',time.monotonic()-t,flush=True)
