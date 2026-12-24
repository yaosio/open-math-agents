"""Compile actual grouped certificate prefixes into kernel-checked
chronological claims. This is a benchmark generator; a prefix pass is
not the full final theorem."""
import gzip,json,sys,collections
from projection_bound import below,bits,add,induced
from disk_oracle import normalize
from static_quick import static
from rank2 import exact_extreme
from symmetric_prefix_certificate import cut_data
from chronological_dominance import inclusion as incl
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
s=open('emit_general_local.py').read();exec(s[s.index('def staticrule('):s.index('def rule(')])
limit=int(sys.argv[2]);start=int(sys.argv[4]) if len(sys.argv)>4 else 0
s=open('verify_unconditional_root.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
nodes=[];prior={};root=None;ix0=0
for mode,obj in stream_items(sys.argv[1]):
 if mode=='root':root=tuple(obj);continue
 if mode!='node':continue
 sid,i,r=obj
 if ix0<start:prior[sid,i]={q:r[q]for q in ('P','k','b')}
 else:nodes.append(obj)
 ix0+=1
 if ix0>=start+limit:break
assert len(nodes)==limit or nodes
N={(s,i):R for s,i,R in nodes}
external={}
bases={}
def refs(R):
 tag,*w=R['rule']
 if tag=='project':return [w[3]]
 if tag=='opening':return [w[1]]
 if tag in ('ref','adjacent-median'):return [w[0]]
 if tag=='grouped':assert not w[1];return [g[-2]for g in w[0]]
 raise ValueError(tag)
for _,_,R in nodes:
 for r in refs(R):
  if r[0]=='base':
   _,tag,P,k,v=r;key=(tag,tuple(P),k);bases[key]=max(v,bases.get(key,0))
  else:
   key=tuple(r[1:]);assert key in N or key in prior
   if key in prior:external[key]=prior[key]
C=[];R=[];idx={};meta={};directMeta={};batchGroups=[];batchSize=16;geometries={};common={tuple(shape):i for i,(shape,_) in enumerate(json.load(open("common-geometry-index.json")))}
def addClaim(key,P,k,v,r):
 idx[key]=len(C);meta[key]=(P,k,v)
 C.append((P,k,v));R.append(r)
def analytic(P,k,v):
 if v==1:return '.zero'
 if static(P,k)>=v:
  r=staticrule(P,k,v)
  if r.startswith('.key'):r=r.replace('.key ','.wordKey '+arr(below(P))+' ',1)
  return r
 assert k==2 and exact_extreme(P,k)>=v,(P,k,v)
 return '.rankTwo'
def target(r):
 if r[0]=='base':return (r[1],tuple(r[2]),r[3])
 return tuple(r[1:])
for key,r in external.items():addClaim(key,tuple(r['P']),r['k'],r['b']+1,'.external')
for (tag,P,k),v in bases.items():addClaim((tag,P,k),P,k,v,'.other ('+analytic(P,k,v)+')')
def ref(P,k,v,r,D=0,U=0,c=0):
 key=target(r);Q,j,w=meta[key];n=len(P)
 S=((1<<n)-1)^(D|U);q=induced(P,S);h=k-D.bit_count()
 B=below(q);D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-h)
 U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=h)
 em=list(bits(S));D|=sum(1<<em[x]for x in bits(D2));U|=sum(1<<em[x]for x in bits(U2))
 S=((1<<n)-1)^(D|U);q=induced(P,S);h=k-D.bit_count()
 assert len(q)==len(Q) and w>=v-c,(key,len(q),len(Q),w,v,c)
 rev=h!=j;assert not rev or h+j==len(q)+1
 f=incl(below(q)if rev else q,Q)
 if f is None and h+j==len(q)+1:rev=not rev;f=incl(below(q)if rev else q,Q)
 assert f is not None
 cut='none'
 if D|U:
  C0,_,_,cc=cutData(P,D,U,k);assert c<=cc;cut='some '+C0
 return f'⟨{idx[key]},{arr(f)},{str(rev).lower()},{cut},{c}⟩'
for sid,i,r in nodes:
 P=tuple(r['P']);k=r['k'];v=r['b']+1;n=len(P);tag,*w=r['rule'];key=(sid,i)
 if tag=='project':
  D,U,c,rr=w;rule='.other (.reference '+ref(P,k,v,rr,D,U,c)+')'
 elif tag=='opening':
  path,rr=w;Q=(0,)*n;refs0=ref(Q,k,v+len(path),rr);steps=[]
  for x,y in path:
   a=add(Q,x,y);d=add(Q,y,x);f=incl(a,d);assert f is not None
   steps.append(f'⟨{x},{y},{arr(f)}⟩');Q=a
  assert Q==P;rule=f'.other (.opening {refs0} ['+', '.join(steps)+'])'
 elif tag=='ref':rule='.other (.reference '+ref(P,k,v,w[0])+')'
 elif tag=='adjacent-median':
  rr=target(w[0]);Q,j,wv=meta[rr];assert P==(0,)*n and n%2 and Q==(0,)*(n-1) and j==k-1 and v==wv+2
  rule=f'.adjacent {idx[rr]}'
 else:
  assert tag=='grouped' and not w[1]
  B=below(P);classes=[(P[x],B[x])for x in range(n)];cls=[classes.index(c)for c in classes]
  groups=[];cover=0;cuts=[];reps=[]
  from benes_route import route,verify
  from pullback_branch_cuts import eligible,cut as cut_raw
  pword=sum(row<<(16*x)for x,row in enumerate(P))
  for D,U,c,rev,f,rr,ps in w[0]:
   cd,Q,j,cc=cutData(P,D,U,k);assert c==cc
   T,h,tv=meta[target(rr)]
   assert tv>=v-1-c and len(T)==len(Q) and h==(len(Q)+1-j if rev else j)
   A=below(Q)if rev else Q
   assert all(T[f[x]]>>f[y]&1 for x,row in enumerate(A)for y in bits(row))
   S,j0,X,Y,_,_=cut_raw(P,D,U,k)
   em=list(bits(S));m=len(T);perm=[None]*16
   for x,y in zip(em,f):perm[x]=y
   unused=[t for t in range(16)if t not in f]
   for x in range(16):
    if perm[x]is None:perm[x]=unused.pop(0)
   rs=route(perm);verify(perm,rs)
   oriented=below(T)if rev else T;qw=sum(row<<(16*x)for x,row in enumerate(oriented))
   qrows=list(oriented)+[0]*(16-m)
   W=sum(1<<(16*x+y)for x in range(16)for y in range(16)if qrows[perm[x]]>>perm[y]&1)
   rect=lambda s,t:sum(t<<(16*x)for x in range(16)if s>>x&1)
   ext=sum(1<<(16*x+y)for x in range(n)for y in range(n)if x!=y and eligible(x,y,D,U,S,X,Y))
   Wr=sum(row<<(16*x)for x,row in enumerate(below(tuple((W>>(16*i))&65535 for i in range(16)))))
   W|=sum(1<<(17*x)for x in bits(S))
   direct=(W&rect(S,S))|ext
   oriented=[]
   for uu,vv in ps:
    if not(direct>>(16*uu+vv)&1):uu,vv=vv,uu
    assert direct>>(16*uu+vv)&1
    oriented.append((uu,vv))
   cov=sum(1<<(16*uu+vv)for uu,vv in oriented)
   assert pword&rect(S,S)&W==pword&rect(S,S)
   shape=(n,D,U);em=list(bits(S));ke=[em.index(x)if x in em else m for x in range(n)]
   if shape in common:gi='CommonGeometry.cg'+str(common[shape])
   else:
    if shape not in geometries:geometries[shape]=(len(geometries),m,ke,em)
    gi='cg'+str(geometries[shape][0])
   zarr='#[]' if c==0 else '#['+cd.rsplit(',#[',1)[1][:-1]
   cut=(gi,zarr,c,S,ext,j-1,max(0,v-c-2))
   if cut not in cuts:cuts.append(cut)
   ci=cuts.index(cut);bi,lane=divmod(len(batchGroups),batchSize)
   batchGroups.append(dict(p=pword,q=qw,S=S,WT=(1<<m)-1,extra=ext,W=W,cov=cov,rs=rs,parent=len(C),target=idx[target(rr)],rev=rev))
   groups.append(f'⟨{bi},{lane},{ci},{idx[target(rr)]},{str(rev).lower()}⟩')
   for x,y in ps:
    reps.append((x,y))
    cover|=(1<<(n*cls[x]+cls[y]))|(1<<(n*cls[y]+cls[x]))
  topo_order=sorted(range(n),key=lambda x:(B[x].bit_count(),x));z=[topo_order.index(x)for x in range(n)];pref=[];M=0
  for x in topo_order:M|=1<<x;pref.append(M)
  assert all(z[x]<z[y]for x,row in enumerate(P)for y in bits(row))
  pivot=topo_order[k-1];assert B[pivot].bit_count()<k-1
  second=[next((x for x in range(i+1,n)if cls[x]==i),i)for i in range(n)]
  direct=all(((u==cls[u] and v==cls[v]) if cls[u]!=cls[v] else set((u,v))=={cls[u],second[cls[u]]})for u,v in reps)
  mode='(.direct '+arr(second)+')' if direct else '(.legacy ['+', '.join(f'({a},{b})'for a,b in reps)+f'] {cover})'
  directMeta[len(C)]=(z,topo_order,pref,pivot,cuts,groups,cls,mode)
  rule=f'.grouped ⟨{arr(z)},{arr(topo_order)},{arr(pref)}⟩ {pivot} '+arr([f'⟨⟨{gi},{zarr},{c},{S},{ext}⟩,{rk},{need}⟩'for gi,zarr,c,S,ext,rk,need in cuts])+' ['+', '.join(groups)+'] '+arr(cls)+' '+mode
 addClaim(key,P,k,v,rule)
def claim(P,k,v):return f'⟨{len(P)},{k-1},{v-1},{sum(row<<(16*i)for i,row in enumerate(P))}⟩'
out=['import DirectProofGroup','import CommonGeometry','import MakeDiagonalCache','import WordRoot','namespace SelectionProjection.Certificate.WideGeneral.Chunk'+str(start),'open MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','set_option linter.unusedVariables false']
N=len(C)
# Chunked packed numeric data, independent actual batch checks.
def pack_expr(v,n):
 if n<=8:return '0x'+format(v,'x')
 h=n//2;mask=(1<<(256*h))-1
 return f'(joinWords {pack_expr(v&mask,h)} {pack_expr(v>>(256*h),h)} {256*h})'
def pack(xs):return sum(w<<(256*i)for i,w in enumerate(xs))
out.append('def joinWords (a b d : ℕ) : ℕ := a ||| (b<<<d)')
for (n,D,U),(gi,m,ke,em) in geometries.items():
 out.append(f'def geom{gi} : CutGeometry := ⟨{n},{m},{D},{U},{arr(ke)},{arr(em)}⟩')
 out.append(f'def cg{gi} : CheckedGeometry := ⟨geom{gi},by decide +kernel⟩')
bn=[]
for i,data in enumerate(C):out.append(f'def wc{i} : WordClaim := {claim(*data)}')
for j in range(0,len(batchGroups),batchSize):
 gs=batchGroups[j:j+batchSize];bi=j//batchSize;log=(len(gs)-1).bit_length();count=1<<log
 rs=[]
 for z in range(7):rs.append(f'({gs[0]["rs"][z][0]},{pack_expr(pack([g["rs"][z][1]for g in gs]),count)})')
 fields=[pack_expr(pack([g[key]for g in gs]),count)for key in ('p','q','S','WT','extra','W','cov')]
 out.append(f'def B{bi} : WideBatch := ⟨{log},'+', '.join(fields[:5])+', ['+', '.join(rs)+'], '+', '.join(fields[5:])+'⟩')
 out.append(f'def K{bi} : CachedWideBatch := ⟨B{bi},'+arr(['⟨'+','.join(str(g[key])for key in ('p','q','S','WT','extra','cov'))+'⟩'for g in gs])+'⟩')
 out.append(f'theorem hB{bi} : diagonalCacheCheck K{bi}=true := CachedWideBatch.diagonalPackedCheck_sound (by decide +kernel)')
 bn.append(bi)
for bi in bn:out.append(f'def cb{bi} : CheckedDiagonalBatch := ⟨K{bi},hB{bi}⟩')
import re
out.append('def externalData : List WordClaim := '+arr([claim(*x)for x in C[:len(external)]])[1:])
def tree(a,b):
 if a==b:return 'True'
 if a+1==b:return f'wc{a}.Sound'
 m=(a+b)//2
 return '('+tree(a,m)+' ∧ '+tree(m,b)+')'
def path(i,a,b):
 if a+1==b:return ''
 m=(a+b)//2
 return '.1'+path(i,a,m) if i<m else '.2'+path(i,m,b)
out.append('def InputSound : Prop := '+tree(0,len(external)))
for i,(data,rule) in enumerate(zip(C,R)):
 refs=[];bs=[]
 def ix(a,j):
  if j not in a:a.append(j)
  return a.index(j)
 if rule=='.external':
  out.append(f'def c{i} (H : InputSound) : CheckedWordClaim := ⟨{claim(*data)},H{path(i,0,len(external))}⟩')
  continue
 if rule.startswith('.adjacent'):
  j=int(rule.split()[1]);assert j<i
  n=len(data[0])-1;k=data[1]-1;b=data[2]-3
  out.append(f'def c{i} (H : InputSound) : CheckedWordClaim := ⟨{claim(*data)},wordAdjacentMedian (n:={n}) (k:={k}) (b:={b}) (by decide) (by decide) (by decide) (by decide) (c{j} H).sound⟩')
  continue
 if rule.startswith('.grouped'):
  z,topo_order,pref,pivot,cuts,groups,cls,mode=directMeta[i]
  out.append(f'def z{i} : PackedTopo := ⟨{arr(z)},{arr(topo_order)},{arr(pref)}⟩')
  out.append(f'theorem hz{i} : packedTopoCheck wc{i}.n wc{i}.word z{i}=true := by decide +kernel')
  for j,(gi,zarr,c,S,ext,rk,need) in enumerate(cuts):
   out.append(f'def pc{i}_{j} : ProvedCut wc{i} := makeProvedCut wc{i} z{i} ⟨⟨{gi},{zarr},{c},{S},{ext}⟩,{rk},{need}⟩ (by decide) (by decide) hz{i} (by decide +kernel)')
  covs=[]
  for j,g in enumerate(groups):
   bi,lane,ci,q,rev=g.strip('⟨⟩').split(',');bi,lane,ci,q=map(int,[bi,lane,ci,q]);assert q<i
   d=batchGroups[bi*batchSize+lane];covs.append(d['cov'])
   rec='⟨'+','.join(str(d[key])for key in ('p','q','S','WT','extra','cov'))+'⟩'
   out.append(f'def gr{i}_{j} (H : InputSound) : ProvedGroup wc{i} := makeProvedGroup wc{i} (c{q} H) pc{i}_{ci} cb{bi} {lane} {rec} {rev} rfl (by change GroupDataMatches wc{i} wc{q} pc{i}_{ci} {rec} cb{bi}.data.base.logSize {lane} {rev}; decide +kernel)')
  grs='['+', '.join(f'gr{i}_{j} H' for j in range(len(groups)))+']'
  wds='['+', '.join(map(str,covs))+']'
  out.append(f'def c{i} (H : InputSound) : CheckedWordClaim := checkedDirectGroups wc{i} z{i} {pivot} {grs} {wds} {arr(cls)} {mode} (by decide) (by decide) (by decide) rfl (by decide +kernel)')
  continue
 elif '.reference' in rule or '.opening' in rule:
  rule=re.sub(r'⟨(\d+),#\[',lambda m:f'⟨{ix(refs,int(m[1]))},#[',rule,count=1)
 assert all(j<i for j in refs)
 out.append(f'def c{i} (H : InputSound) : CheckedWordClaim := checkedPopRankStepPure '+arr(['c'+str(j)+' H' for j in refs])[1:]+' '+arr(['wc'+str(j)for j in refs])[1:]+' '+arr(['cb'+str(j)for j in bs])+f' wc{i} ({rule}) rfl (by decide +kernel)')
out.append(f'theorem finalClaim (H : InputSound) : ({claim(*C[-1])} : WordClaim).Sound := (c{N-1} H).sound')
if tuple(nodes[-1][:2])==root:
 out.append('theorem finalNo28 (H : InputSound) : ¬ ∃ t : LTSSelect16Statement.Tree,t.Selects8 ∧ t.depth≤28 := wordRoot_no28 (finalClaim H)')
out.append('#print axioms finalClaim\nend SelectionProjection.Certificate.WideGeneral.Chunk'+str(start))
open(sys.argv[3],'w').write('\n'.join(out)+'\n')
open(sys.argv[3]+'.index.json','w').write(json.dumps({'start':start,'input_tree':True,'count':len(nodes),'external':[[list(key),idx[key]]for key in external],'nodes':[[[sid,i],idx[(sid,i)]]for sid,i,_ in nodes]}))
print('start',start,'external',len(external),'nodes',limit,'base claims',len(bases),'claims',N,'batches',len(bn),'groups',len(batchGroups),'local wide bytes',len('\n'.join(out)))
