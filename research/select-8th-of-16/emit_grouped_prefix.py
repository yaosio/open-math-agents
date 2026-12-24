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
G=json.load(gzip.open(sys.argv[1],'rt'));limit=int(sys.argv[2]);nodes=G['nodes'][:limit]
N={(s,i):R for s,i,R in nodes}
baseMap={(tag,tuple(P),k):v for tag,P,k,v in G['base']}
bases={}
def refs(R):
 tag,*w=R['rule']
 if tag=='project':return [w[3]]
 if tag=='opening':return [w[1]]
 if tag=='ref':return [w[0]]
 if tag=='grouped':assert not w[1];return [g[-2]for g in w[0]]
 raise ValueError(tag)
for _,_,R in nodes:
 for r in refs(R):
  if r[0]=='base':
   _,tag,P,k,v=r;key=(tag,tuple(P),k);bases[key]=max(v,bases.get(key,0))
  else:assert tuple(r[1:])in N
C=[];R=[];idx={};meta={}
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
 else:
  assert tag=='grouped' and not w[1]
  B=below(P);classes=[(P[x],B[x])for x in range(n)];cls=[classes.index(c)for c in classes]
  groups=[];cover=0
  for D,U,c,rev,f,rr,ps in w[0]:
   cut,Q,j,cc=cutData(P,D,U,k);assert c==cc
   T,h,tv=meta[target(rr)]
   assert tv>=v-1-c and len(T)==len(Q) and h==(len(Q)+1-j if rev else j)
   A=below(Q)if rev else Q
   assert all(T[f[x]]>>f[y]&1 for x,row in enumerate(A)for y in bits(row))
   gr=f'⟨{cut},{c},⟨{idx[target(rr)]},{arr(f)},{str(rev).lower()},none,0⟩⟩'
   groups.append(f'⟨{gr},['+', '.join(f'({x},{y})'for x,y in ps)+']⟩')
   for x,y in ps:cover|=(1<<(n*cls[x]+cls[y]))|(1<<(n*cls[y]+cls[x]))
  rule='.grouped ['+',\n'.join(groups)+'] '+arr(cls)+f' {cover}'
 addClaim(key,P,k,v,rule)
def claim(P,k,v):return f'⟨{len(P)},{k-1},{v-1},{arr(P)}⟩'
def packed(P,k,v):return str(len(P)|((k-1)<<5)|((v-1)<<10)|sum(row<<(16+16*i)for i,row in enumerate(P)))
out=['import LookupTree','import PackedClaimData','import GroupedLedger','namespace SelectionProjection.Certificate.GroupedGeneral','open MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
width=8;chunk=1;N=len(C)
def trie(xs):
 if not xs:return '.empty'
 if len(xs)==1:return '(.leaf '+xs[0]+')'
 return '(.branch '+trie(xs[::2])+' '+trie(xs[1::2])+')'
for tag,values,T in [('c',[packed(*x)for x in C],'ℕ'),('r',R,'GroupedRule')]:
 names=[]
 for i in range(0,N,width):
  name=f'{tag}block{i//width}';names.append(name)
  out.append(f'def {name} : List {T} := ['+',\n'.join(values[i:i+width])+']')
 out.append(f'def {tag}Tree : LookupTree (List {T}) := '+trie(names))
out.append(f'def C : ClaimLookup := packedClaimLookup {width} cTree')
out.append(f'def R : ℕ → Option GroupedRule := treeBlockLookup {width} rTree')
tree=[]
for i in range(N):
 nm=f'ch{i}';tree.append((i,1,nm));out.append(f"theorem {nm} : (List.range' {i} 1).all (checkAt C R)=true := by decide +kernel")
lev=0
while len(tree)>1:
 nxt=[]
 for i in range(0,len(tree),2):
  if i+1==len(tree):nxt.append(tree[i]);continue
  a,m,h=tree[i];b,q,j=tree[i+1];assert a+m==b
  nm=f'glue{lev}_{i//2}';out.append(f"theorem {nm} : (List.range' {a} {m+q}).all (checkAt C R)=true := NatGeneral.rangeGlue {h} {j}")
  nxt.append((a,m+q,nm))
 tree=nxt;lev+=1
a,m,h=tree[0]
out.append(f'theorem finalClaim : ({claim(*C[-1])} : PackedClaim).Sound := by\n  exact checkRange_sound C R {N} {h} {N-1} (by decide) _ (by rfl)')
out.append('#print axioms finalClaim\nend SelectionProjection.Certificate.GroupedGeneral')
open(sys.argv[3],'w').write('\n'.join(out)+'\n')
print('nodes',limit,'base claims',len(bases),'claims',N,'grouped ledger bytes',len('\n'.join(out)))
