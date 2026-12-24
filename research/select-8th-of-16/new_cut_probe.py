"""Probe whether searching the entire earlier proof bank for dense
hard superposets gives better grouped covers than reusing existing groups.
All added candidates are independently checked for rank, budget,
permutation and relation inclusion before they are used."""
import ctypes,gzip,json,sys,collections,time,random,os
os.environ['SELECTION_NORMAL_CACHE']='1'
from projection_bound import below,bits
from disk_oracle import normalize
from pullback_branch_cuts import cut,eligible
lib=ctypes.CDLL('./libdense_group_candidates_equal.so')
lib.add_claim.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int]
lib.sort_claims.argtypes=[]
lib.dense_candidates.argtypes=[ctypes.POINTER(ctypes.c_uint16),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.POINTER(ctypes.c_int)]
lib.dense_candidates.restype=ctypes.c_int
s=open('verify_unconditional_root.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
N={};byid={};samples=[];cnt=collections.Counter();rng=random.Random(1834);t=time.monotonic()
def insert(i,r,P,k,v):
 P,k=normalize(tuple(P),k)
 N[tuple(r[1:]) if r[0]=='node' else (r[1],tuple(r[2]),r[3])]=(P,k,v)
 byid[i]=(P,k,v,r)
 lib.add_claim((ctypes.c_uint16*len(P))(*P),len(P),k,v,i)
for mode,obj in stream_items(sys.argv[1]):
 if mode=='node':
  sid,j,R=obj;i=cnt['nodes'];cnt['nodes']+=1
  insert(i,['node',sid,j],R['P'],R['k'],R['b']+1)
  if R['rule'][0]=='grouped':
   cnt['branches']+=1
   if rng.random()<float(sys.argv[2]):samples.append((i,R))
 elif mode=='base':
  tag,P,k,v=obj;i=-1-cnt['bases'];cnt['bases']+=1;insert(i,['base',tag,P,k,v],P,k,v)
lib.sort_claims();print('loaded',cnt,'sample',len(samples),'sec',time.monotonic()-t,flush=True)
def refmeta(r):
 return N[tuple(r[1:]) if r[0]=='node' else (r[1],tuple(r[2]),r[3])]
def coverage(gs,P,k,b,reps):
 D,U,c,rev,f,r,ps=gs
 S,j,X,Y,cc,Q=cut(P,D,U,k);assert cc==c
 T,h,v=refmeta(r);assert len(T)==len(Q) and h==(len(Q)+1-j if rev else j) and v>=b-c
 A=below(Q)if rev else Q;assert sorted(f)==list(range(len(Q)))
 assert all(T[f[x]]>>f[y]&1 for x,row in enumerate(A)for y in bits(row))
 em={x:i for i,x in enumerate(bits(S))};M=0
 for i,(x,y)in enumerate(reps):
  if S>>x&1 and S>>y&1:
   u,w=f[em[x]],f[em[y]]
   if T[u]>>w&1 or T[w]>>u&1:M|=1<<i
  elif eligible(x,y,D,U,S,X,Y):M|=1<<i
 return M
def greedy(masks):
 rem=0
 for m in masks:rem|=m
 ng=[]
 while rem:
  j=max(range(len(masks)),key=lambda i:(masks[i]&rem).bit_count());M=masks[j]&rem;assert M
  ng.append(j);rem^=M
 return ng
def small_ideals(pred,limit):
 n=len(pred);seen={0};level={0}
 for step in range(limit):
  nxt=set()
  for D in level:
   for x in range(n):
    if D>>x&1 or pred[x]&~D:continue
    nxt.add(D|1<<x)
  nxt-=seen;seen|=nxt;level=nxt
  if not level:break
 return seen
def new_cuts(P,k,b,reps,existing,cap=128):
 B=below(P);n=len(P);Ds=small_ideals(B,4);Us=small_ideals(P,4)
 options=[]
 for D in Ds:
  for U in Us:
   if D&U or (D|U).bit_count()>5:continue
   if not (D|U):continue
   C=cut(P,D,U,k)
   if C is None:continue
   S,j,X,Y,c,Q=C
   if (D,U,c) in existing or b-c<1:continue
   cover=sum(eligible(x,y,D,U,S,X,Y) for x,y in reps)
   if cover<3:continue
   options.append((cover,(D|U).bit_count(),D,U,c))
 options.sort(reverse=True)
 return [(D,U,c)for _,_,D,U,c in options[:cap]]
for no,(i,R) in enumerate(samples):
 P=tuple(R['P']);k=R['k'];b=R['b'];gs=R['rule'][1];reps=[tuple(x)for g in gs for x in g[-1]]
 masks=[coverage(g,P,k,b,reps)for g in gs];old=len(greedy(masks))
 oldcuts=set(tuple(g[:3])for g in gs)
 cuts=new_cuts(P,k,b,reps,oldcuts)
 cnt['potential cuts']+=len(cuts)
 for D,U,c in cuts:
  S,j,X,Y,cc,Q=cut(P,D,U,k);assert c==cc;n=len(Q)
  out=(ctypes.c_int*(18*8))()
  m=lib.dense_candidates((ctypes.c_uint16*n)(*Q),n,j,b-c,i,100,8,out)
  cnt['queries']+=1;cnt['new candidate']+=m
  for z in range(m):
   id,rev=out[18*z],bool(out[18*z+1]);T,h,v,r=byid[id]
   assert id<i
   f=list(out[18*z+2:18*z+2+n])
   g=[D,U,c,rev,f,r,[]]
   M=coverage(g,P,k,b,reps)
   if M and M not in masks:masks.append(M)
 new=len(greedy(masks));cnt['old groups']+=old;cnt['new groups']+=new;cnt['improved']+=new<old;cnt['nodes sampled']+=1
 if no%100==0:print(cnt,'sec',time.monotonic()-t,flush=True)
print('FINAL',cnt,'sec',time.monotonic()-t,flush=True)
