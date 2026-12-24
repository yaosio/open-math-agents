"""Relabel every certified partial order by one topological ordering.
Transport the explicit group embeddings and comparison reps, not just
the state words. This is a candidate transform, checked independently."""
import gzip,json,sys,collections,time
from projection_bound import below,bits
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
def trans(P):
 B=below(P);order=sorted(range(len(P)),key=lambda x:(B[x].bit_count(),x))
 inv=[0]*len(P)
 for i,x in enumerate(order):inv[x]=i
 Q=tuple(sum(1<<inv[y]for y in bits(P[x]))for x in order)
 assert all(not(row&((1<<(i+1))-1))for i,row in enumerate(Q))
 return Q,inv,order
def mask(m,inv):return sum(1<<inv[x]for x in bits(m))
meta={};bases={};count=0;t=time.monotonic()
def ref(r):
 if r[0]=='node':return r,meta[tuple(r[1:])]
 _,tag,P,k,v=r;key=(tag,tuple(P),k);Q,inv,order=trans(tuple(P))
 basekey=(tag,Q,k);bases[basekey]=max(v,bases.get(basekey,-99))
 return ['base',tag,Q,k,v],(inv,order)
with gzip.open(sys.argv[2],'wt',compresslevel=3) as out:
 for mode,obj in stream_items(sys.argv[1]):
  if mode=='root':out.write('{"root":'+json.dumps(obj,separators=(',',':'))+',"nodes":[');continue
  if mode!='node':continue
  sid,i,R=obj;P=tuple(R['P']);n=len(P);Q,inv,order=trans(P);tag,*w=R['rule']
  if tag=='grouped':
   gs=[]
   for D,U,c,rev,f,r,ps in w[0]:
    nr,(tinv,torder)=ref(r)
    S=((1<<n)-1)^(D|U);em=list(bits(S));emnew=[x for x in order if S>>x&1]
    ff=[tinv[f[em.index(x)]] for x in emnew]
    gs.append([mask(D,inv),mask(U,inv),c,rev,ff,nr,[[inv[x],inv[y]]for x,y in ps]])
   rule=[tag,gs,[]]
  elif tag=='project':
   D,U,c,r=w;rule=[tag,mask(D,inv),mask(U,inv),c,ref(r)[0]]
  elif tag=='opening':
   path,r=w;rule=[tag,[[inv[x],inv[y]]for x,y in path],ref(r)[0]]
  elif tag in ('ref','adjacent-median'):rule=[tag,ref(w[0])[0]]
  else:raise ValueError(tag)
  meta[sid,i]=(inv,order)
  out.write((','if count else '')+json.dumps([sid,i,dict(R,P=Q,rule=rule)],separators=(',',':')));count+=1
 out.write('],"base":'+json.dumps([[tag,P,k,v]for (tag,P,k),v in bases.items()],separators=(',',':'))+'}')
print('relabelled',count,'nodes',len(bases),'bases',time.monotonic()-t,flush=True)
