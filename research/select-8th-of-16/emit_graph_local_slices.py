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
C=[];R=[];idx={};meta={};batchGroups=[];batchSize=64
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
   cov=((W|Wr)&rect(S,S))|ext
   assert pword&rect(S,S)&W==pword&rect(S,S)
   cut=(cd,c,S,ext)
   if cut not in cuts:cuts.append(cut)
   ci=cuts.index(cut);bi,lane=divmod(len(batchGroups),batchSize)
   batchGroups.append(dict(p=pword,q=qw,S=S,WT=(1<<m)-1,extra=ext,W=W,cov=cov,rs=rs))
   groups.append(f'⟨{bi},{lane},{ci},{idx[target(rr)]},{str(rev).lower()}⟩')
   for x,y in ps:
    reps.append((x,y))
    cover|=(1<<(n*cls[x]+cls[y]))|(1<<(n*cls[y]+cls[x]))
  rule='.grouped '+arr([f'⟨{cd},{c},{S},{ext}⟩'for cd,c,S,ext in cuts])+' ['+', '.join(groups)+'] ['+', '.join(f'({a},{b})'for a,b in reps)+'] '+arr(cls)+f' {cover}'
 addClaim(key,P,k,v,rule)
def claim(P,k,v):return f'⟨{len(P)},{k-1},{v-1},{sum(row<<(16*i)for i,row in enumerate(P))}⟩'
out=['import GraphChunkSlices','import WordRoot','namespace SelectionProjection.Certificate.WideGeneral.Chunk'+str(start),'open MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000','set_option linter.unusedVariables false']
N=len(C)
# Chunked packed numeric data, independent actual batch checks.
def pack_expr(v,n):
 if n<=8:return '0x'+format(v,'x')
 h=n//2;mask=(1<<(256*h))-1
 return f'(joinWords {pack_expr(v&mask,h)} {pack_expr(v>>(256*h),h)} {256*h})'
def pack(xs):return sum(w<<(256*i)for i,w in enumerate(xs))
out.append('def joinWords (a b d : ℕ) : ℕ := a ||| (b<<<d)')
bn=[]
for j in range(0,len(batchGroups),batchSize):
 gs=batchGroups[j:j+batchSize];bi=j//batchSize;log=(len(gs)-1).bit_length();count=1<<log
 fields=[pack_expr(pack([g[key]for g in gs]),count)for key in ('p','q','S','WT','extra','W','cov')]
 rs=[]
 for z in range(7):rs.append(f'({gs[0]["rs"][z][0]},{pack_expr(pack([g["rs"][z][1]for g in gs]),count)})')
 out.append(f'def B{bi} : WideBatch := ⟨{log},'+', '.join(fields[:5])+', ['+', '.join(rs)+'], '+', '.join(fields[5:])+'⟩')
 out.append(f'def K{bi} : CachedWideBatch := ⟨B{bi},'+arr(['⟨'+','.join(str(g[key])for key in ('p','q','S','WT','extra','cov'))+'⟩'for g in gs])+'⟩')
 out.append(f'theorem hB{bi} : K{bi}.check=true := CachedWideBatch.packedCheck_sound (by decide +kernel)')
 bn.append(bi)
for bi in bn:out.append(f'def cb{bi} : CheckedCacheBatch := ⟨K{bi},hB{bi}⟩')
out.append('def externalData : List WordClaim := '+arr([claim(*x)for x in C[:len(external)]])[1:])
out.append('def internalData : Array WordClaim := '+arr([claim(*x)for x in C[len(external):]]))
out.append('def claims : Array WordClaim := externalData.toArray++internalData')
out.append('def InputSound : Prop := ∀ i : Fin externalData.length, externalData[i.val].Sound')
import re
for i,data in enumerate(C):out.append(f'def wc{i} : WordClaim := {claim(*data)}')
local=[]
for i,rule in enumerate(R[len(external):],len(external)):
 refs=[]
 def ix(j):
  if j not in refs:refs.append(j)
  return refs.index(j)
 if rule.startswith('.grouped'):
  def sub(m):
   b,l,c,q,rev=m.groups();return f'⟨{b},{l},{c},{ix(int(q))},{rev}⟩'
  rule=re.sub(r'⟨(\d+),(\d+),(\d+),(\d+),(true|false)⟩',sub,rule)
  rule='.word ('+rule+')'
 elif rule.startswith('.adjacent'):
  rule=f'.adjacent {ix(int(rule.split()[1]))}'
 else:
  if '.reference' in rule or '.opening' in rule:
   rule=re.sub(r'⟨(\d+),#\[',lambda m:f'⟨{ix(int(m[1]))},#[',rule,count=1)
  rule='.word ('+rule+')'
 local.append('⟨['+', '.join(f'({j},wc{j})'for j in refs)+'], '+rule+'⟩')
width=8
nw=(len(local)+width-1)//width
for j in range(nw):
 bs=[]
 def sub(m):
  b,l,c,q,rev=m.groups();b=int(b)
  if b not in bs:bs.append(b)
  return f'⟨{bs.index(b)},{l},{c},{q},{rev}⟩'
 local_rules=[re.sub(r'⟨(\d+),(\d+),(\d+),(\d+),(true|false)⟩',sub,r)for r in local[j*width:(j+1)*width]]
 out.append(f'def batches{j} : Array CheckedCacheBatch := '+arr(['cb'+str(b)for b in bs]))
 out.append(f'def rules{j} : Array LocalGraphRule := '+arr(local_rules))
 out.append(f'theorem hSlice{j} : graphSliceCheck claims (localCacheLookup batches{j}) {len(external)+j*width} rules{j}=true := by decide +kernel')
out.append('theorem stepsCovered : ∀ j, externalData.length≤j → j<claims.size → ∃ bs : Array CheckedCacheBatch, ∃ r,graphLocalRuleCheck claims (localCacheLookup bs) j 0 r=true := by')
out.append(f'  intro j h1 h2\n  change {len(external)}≤j at h1\n  change j<{len(C)} at h2\n  let b:=(j-{len(external)})/8\n  let r:=(j-{len(external)})%8\n  have hr:r<8 := Nat.mod_lt _ (by decide)\n  have he:{len(external)}+b*8+r=j := by\n    have h:=Nat.mod_add_div (j-{len(external)}) 8\n    dsimp [b,r]\n    omega\n  have hb:b<{nw}:=by omega\n  interval_cases b')
for j in range(nw):
 out.append(f'  · rw [←he]\n    refine ⟨batches{j}, ?_⟩\n    exact graphSliceCheck_covers hSlice{j} r (by change r<{min(width,len(local)-j*width)}; omega)')
out.append('theorem allSound (H : InputSound) : ∀ (i : ℕ) (q : WordClaim), claims[i]?=some q → q.Sound := graphCoveredLocal_sound (graphInputsOfList externalData internalData H) stepsCovered')
out.append(f'theorem finalClaim (H : InputSound) : ({claim(*C[-1])} : WordClaim).Sound := allSound H {N-1} _ (by rfl)')
if tuple(nodes[-1][:2])==root:
 out.append('theorem finalNo28 (H : InputSound) : ¬ ∃ t : LTSSelect16Statement.Tree,t.Selects8 ∧ t.depth≤28 := wordRoot_no28 (finalClaim H)')
out.append('#print axioms finalClaim\nend SelectionProjection.Certificate.WideGeneral.Chunk'+str(start))
open(sys.argv[3],'w').write('\n'.join(out)+'\n')
open(sys.argv[3]+'.index.json','w').write(json.dumps({'start':start,'count':len(nodes),'external':[[list(key),idx[key]]for key in external],'nodes':[[[sid,i],idx[(sid,i)]]for sid,i,_ in nodes]}))
print('start',start,'external',len(external),'nodes',limit,'base claims',len(bases),'claims',N,'batches',len(bn),'groups',len(batchGroups),'local wide bytes',len('\n'.join(out)))
