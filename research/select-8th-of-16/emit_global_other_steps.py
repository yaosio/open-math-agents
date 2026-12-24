"""Exact global-ID witnesses for analytic bases, ordinary references,
openings, adjacent transfer, and mixed charged-group fallback."""
import json,gzip,sys,collections
from projection_bound import below,bits,add,induced
from static_quick import static
from rank2 import exact_extreme
from symmetric_prefix_certificate import cut_data
from chronological_dominance import inclusion as incl
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
s=open('emit_general_local.py').read();exec(s[s.index('def staticrule('):s.index('def rule(')])
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
ix=json.load(open('global-claim-index.json'))
baseid={(tag,tuple(P),k,v):i for tag,P,k,v,i in ix['bases']}
nodeid={(s,i):idx for s,i,idx in ix['nodes']}
meta={};chosen=[];cts=collections.Counter()
limits={'base':16,'project':12,'opening':2,'adjacent-median':1,'mixed':2}
if len(sys.argv)>2 and not sys.argv[1].startswith('--'):limits[sys.argv[1]]=int(sys.argv[2])
def getref(r):
 if r[0]=='base':
  _,tag,P,k,v=r;P=tuple(P);return baseid[tag,P,k,v],P,k,v
 s,i=r[1:];P,k,v=meta[s,i];return nodeid[s,i],P,k,v
def analytic(P,k,v):
 if v==1:return '.zero'
 if static(P,k)>=v:
  out=staticrule(P,k,v)
  if out.startswith('.key'):out=out.replace('.key ','.wordKey '+arr(below(P))+' ',1)
  return out
 assert k==2 and exact_extreme(P,k)>=v
 return '.rankTwo'
def ref(P,k,v,r,D=0,U=0,c=0):
 rid,Q,j,w=getref(r);n=len(P)
 S=((1<<n)-1)^(D|U);q=induced(P,S);h=k-D.bit_count()
 B=below(q);D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-h)
 U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=h)
 em=list(bits(S));D|=sum(1<<em[x]for x in bits(D2));U|=sum(1<<em[x]for x in bits(U2))
 S=((1<<n)-1)^(D|U);q=induced(P,S);h=k-D.bit_count()
 assert len(q)==len(Q) and w>=v-c,(r,len(q),len(Q),w,v,c)
 rev=h!=j;assert not rev or h+j==len(q)+1
 f=incl(below(q)if rev else q,Q)
 if f is None and h+j==len(q)+1:rev=not rev;f=incl(below(q)if rev else q,Q)
 assert f is not None
 cut='none'
 if D|U:
  C0,_,_,cc=cutData(P,D,U,k);assert c<=cc;cut='some '+C0
 return f'⟨{rid},{arr(f)},{str(rev).lower()},{cut},{c}⟩'
def mixed(P,k,v,groups):
 if '--compact-mixed' not in sys.argv:
  n=len(P);B=below(P);cl=[(P[x],B[x])for x in range(n)];cls=[cl.index(x)for x in cl]
  G=[];cover=0
  for D,U,c,rev,f,rr,ps in groups:
   C0,Q,j,cc=cutData(P,D,U,k);assert c==cc
   rid,T,h,tv=getref(rr);assert tv>=v-1-c and len(T)==len(Q)
   assert h==(len(Q)+1-j if rev else j)
   # The original grouped rule stores the same verified retained
   # permutation, cut and representative pairs.
   R=f'⟨{rid},{arr(f)},{str(rev).lower()},none,0⟩'
   pairs='['+', '.join(f'({x},{y})'for x,y in ps)+']'
   G.append(f'⟨⟨{C0},{c},{R}⟩,{pairs}⟩')
   for x,y in ps:cover|=1<<(n*cls[x]+cls[y])|1<<(n*cls[y]+cls[x])
  return f'.direct (.grouped ['+', '.join(G)+f'] {arr(cls)} {cover})'
 G=[]
 for D,U,c,rev,f,rr,ps in groups:
  rid,T,h,tv=getref(rr)
  assert tv>=v-1-c
  perm=sum(x<<(4*i)for i,x in enumerate(f))
  pairs=sum((16*x+y)<<(8*i)for i,(x,y)in enumerate(ps))
  G.append(f'⟨{D},{U},{c},{rid},{str(rev).lower()},{perm},{pairs},{len(ps)}⟩')
 return '.mixed ['+', '.join(G)+']'

for tag,P,k,v,i in ix['bases']:
 if cts['base']>=limits['base']:break
 P=tuple(P);chosen.append((i,'.direct (.other ('+analytic(P,k,v)+'))'));cts['base']+=1
for m,o in stream_items('root-topological-weighted.json.gz'):
 if m!='node':continue
 sid,i,r=o;P=tuple(r['P']);k=r['k'];v=r['b']+1;rid=nodeid[sid,i];tag,*w=r['rule']
 key='mixed' if tag=='grouped' and any(g[2]for g in w[0]) else tag
 if key in limits and cts[key]<limits[key]:
  if tag=='project':
   D,U,c,rr=w;rule='.direct (.other (.reference '+ref(P,k,v,rr,D,U,c)+'))'
  elif tag=='opening':
   path,rr=w;Q=(0,)*len(P);r0=ref(Q,k,v+len(path),rr);steps=[]
   for x,y in path:
    a=add(Q,x,y);d=add(Q,y,x);f=incl(a,d);assert f is not None
    steps.append(f'⟨{x},{y},{arr(f)}⟩');Q=a
   assert Q==P;rule=f'.direct (.other (.opening {r0} ['+', '.join(steps)+']))'
  elif tag=='adjacent-median':rule=f'.adjacent {getref(w[0])[0]}'
  else:
   assert tag=='grouped'and not w[1];rule=mixed(P,k,v,w[0])
  chosen.append((rid,rule));cts[key]+=1
 meta[sid,i]=(P,k,v)
 if all(cts[x]>=y for x,y in limits.items()):break
print('other actual sample',cts,flush=True)
o=['import GlobalOtherSteps','import GlobalCompactClaims','namespace SelectionProjection.Certificate.WideGeneral.GlobalOtherBench',
   'open GlobalCompactClaims','set_option maxRecDepth 1000000','set_option maxHeartbeats 200000000',
   'def entries : List GlobalOtherEntry := ['+', '.join(f'⟨{i},{rule}⟩'for i,rule in chosen)+']',
   'theorem checked : globalOtherBatchCheck BT T.count entries=true := by decide +kernel',
   'theorem batchSound {i:ℕ} (hi:(globalOtherMask entries).testBit i=true) (he:∀ j,j<i→(T.claim j).Sound):(T.claim i).Sound :=',
   '  globalOtherBatch_sound hCapacity checked hi he',
   '#print axioms batchSound','end SelectionProjection.Certificate.WideGeneral.GlobalOtherBench']
if '--compact-mixed' in sys.argv:
 o=[x.replace('import GlobalOtherSteps','import GlobalCompactOtherSteps').replace('List GlobalOtherEntry','List CompactOther.GlobalOtherEntry').replace('globalOtherBatchCheck','CompactOther.globalOtherBatchCheck').replace('globalOtherMask','CompactOther.globalOtherMask').replace('globalOtherBatch_sound','CompactOther.globalOtherBatch_sound') for x in o]
open('GlobalOtherBench.lean','w').write('\n'.join(o)+'\n')
print('entries',len(chosen),'source',sum(len(x)+1 for x in o),flush=True)
