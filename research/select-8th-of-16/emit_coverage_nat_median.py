"""Compile a chronological graph to checked Lean local proof nodes.
The first pass treats the remaining nonanalytic base contracts as
explicit hypotheses, not axioms. The same emitter can replace them
by named proofs as each dependency is discharged.
"""
import json,gzip,sys,collections,re
from projection_bound import below,bits,add,induced
from static_quick import static
from rank2 import exact_extreme
from disk_oracle import normalize
from symmetric_prefix_certificate import cut_data
from itertools import combinations
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
from chronological_dominance import inclusion as incl
s=open('emit_general_local.py').read();exec(s[s.index('def staticrule('):s.index('def rule(')])
with gzip.open(sys.argv[1],'rt')as f:G=json.load(f)
limit=int(sys.argv[2]) if len(sys.argv)>2 else len(G['nodes'])
baseMap={(tag,tuple(P),k):v for tag,P,k,v in G['base']}
N={(sid,i):(tuple(r['P']),r['k'],r['b']+1)for sid,i,r in G['nodes']}
record={(sid,i):r for sid,i,r in G['nodes']}
uses=collections.Counter()
for _,_,r in G['nodes']:
 tag,*args=r['rule'];refs=[args[0]] if tag=='ref' else [args[3]] if tag=='project' else [args[1]]if tag=='opening' else [m[-1]for m in args[0]]if tag=='branch'else []
 for rr in refs:
  if rr[0]=='node':uses[tuple(rr[1:])]+=1
inlined=0

assert limit>0
names={};ordered=[];hypotheses=[]
def name(r):
 if r[0]=='base':
  _,tag,P,k,v=r;P=tuple(P);key=('base',tag,P,k);v=baseMap[tag,P,k]
  if key not in names:
   names[key]=f'a{len(ordered)}';ordered.append((names[key],P,k,v,tag))
   if tag not in ('static','extreme'):hypotheses.append(names[key])
  return names[key],P,k,v
 _,sid,i=r;key=('node',sid,i);P,k,v=N[sid,i]
 assert key in names
 return names[key],P,k,v
def ref(P,k,v,r,prior,D=0,U=0,c=0):
 nm,Q,j,w=name(r)
 n=len(P);S=((1<<n)-1)&~(D|U);q=induced(P,S);h=k-D.bit_count()
 B=below(q);D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-h)
 U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=h)
 assert not D2&U2
 em=list(bits(S));D|=sum(1<<em[x]for x in bits(D2));U|=sum(1<<em[x]for x in bits(U2))
 S=((1<<n)-1)&~(D|U);q=induced(P,S);h=k-D.bit_count()
 assert len(q)==len(Q) and w>=v-c,(nm,len(q),len(Q),w,v,c)
 rev=h!=j
 assert not rev or h==len(q)+1-j
 f=incl(below(q)if rev else q,Q)
 if f is None:
  assert h==len(q)+1-j;rev=not rev;f=incl(below(q)if rev else q,Q)
 assert f is not None,(P,k,r,D,U)
 # Inline a single-use projection into its caller's reference. All
 # pulled-back cuts and charges are checked by the semantic checker.
 # This keeps expensive shared projections as named lemmas.
 global inlined
 if r[0]=='node' and uses[tuple(r[1:])]==1:
  w0=record[tuple(r[1:])]['rule']
  if w0[0]=='project':
   Dt,Ut,ct,r2=w0[1:]
   _,_,_,v2=name(r2)
   em=list(bits(S));d2=u2=0
   for x in range(len(q)):
    if Dt>>f[x]&1:d2|=1<<em[x]
    if Ut>>f[x]&1:u2|=1<<em[x]
   if rev:d2,u2=u2,d2
   dn,un=D|d2,U|u2
   try:
    C,_,_,cc=cutData(P,dn,un,k)
    cn=max(c,v-v2,0)
    assert cn<=cc and cn<=v-1
    tmp=prior.copy()
    result=ref(P,k,v,r2,tmp,dn,un,cn)
    prior[:]=tmp;inlined+=1;return result
   except (AssertionError,ValueError):pass
 cut='none'
 if D|U:
  C,_,_,cc=cutData(P,D,U,k);assert c<=cc;cut=f'some {C}'
 if nm not in prior:prior.append(nm)
 return f'⟨{prior.index(nm)},{arr(f)},{str(rev).lower()},{cut},{c}⟩'
def analytic(P,k,v):
 if v<=0:raise ValueError('negative budget must be removed before Lean')
 if static(P,k)>=v:
  r=staticrule(P,k,v)
  if r.startswith('.key'):r=r.replace('.key ','.wordKey '+arr(below(P))+' ',1)
  return r
 assert k==2 and exact_extreme(P,k)>=v,(P,k,v)
 return '.rankTwo'
rules=[]
for sid,i,R in G['nodes'][:limit]:
 P=tuple(R['P']);k=R['k'];v=R['b']+1;n=len(P)
 if v<=0:continue
 tag,*w=R['rule'];prior=[]
 if v==1:rule='.zero'
 elif tag=='static':rule=analytic(P,k,v)
 elif tag=='ref':rule='.reference '+ref(P,k,v,w[0],prior)
 elif tag=='project':
  D,U,c,r=w;rule='.reference '+ref(P,k,v,r,prior,D,U,c)
 elif tag=='opening':
  path,r=w;Q=(0,)*n;rr=ref(Q,k,v+len(path),r,prior);steps=[]
  for x,y in path:
   A=add(Q,x,y);B=add(Q,y,x);f=incl(A,B);assert f is not None
   steps.append(f'⟨{x},{y},{arr(f)}⟩');Q=A
  assert Q==P;rule=f'.opening {rr} ['+', '.join(steps)+']'
 else:
  assert tag=='branch'
  cuts=[];cutmap={};reps=[];choices=[];mapping={};pick=[0]*(n*n)
  B=below(P);cls=[(P[x],B[x])for x in range(n)]
  clsIdx=[cls.index(c)for c in cls]
  for mode,a,d,*args in w[0]:
   if mode=='direct':
    dr,r=args;child=add(P,a,d)if dr==0 else add(P,d,a);rr=ref(child,k,v-1,r,prior)
    choice=lambda flip:f'.direct {str((dr==0)!=flip).lower()} {rr}'
   else:
    D,U,c,side,r=args;C,Q,j,cc=cutData(P,D,U,k);assert cc==c
    key=(D,U,c)
    if key not in cutmap:cutmap[key]=len(cuts);cuts.append(f'⟨{C},{c}⟩')
    ci=cutmap[key]
    if mode=='extra':
     rr=ref(Q,j,v-1-c,r,prior);choice=lambda flip:f'.extra {ci} {rr}'
    else:
     assert mode=='retained';em=list(bits(((1<<n)-1)&~(D|U)));x,y=em.index(a),em.index(d)
     child=add(Q,x,y)if side==0 else add(Q,y,x);rr=ref(child,j,v-1-c,r,prior)
     choice=lambda flip:f'.retained {ci} {str((side==0)!=flip).lower()} {rr}'
   for x,y,flip in [(a,d,False),(d,a,True)]:
    typ=(cls[x],cls[y])
    if typ in mapping:continue
    mapping[typ]=len(reps);reps.append(f'({x},{y})');choices.append(choice(flip))
  for x,y in combinations(range(n),2):
   if (P[x]|B[x])>>y&1:continue
   pick[x*n+y]=mapping[cls[x],cls[y]];pick[y*n+x]=mapping[cls[y],cls[x]]
  rule=f'.classFirst {arr(cuts)} {arr(reps)} {arr(clsIdx)} {arr(pick)} {arr(choices)}'
 nm=f'c{len(rules)}';names['node',sid,i]=nm;rules.append((nm,P,k,v,rule,prior))
# Only retain lemmas used transitively by the emitted root.
before=len(rules)
byname={r[0]:r for r in rules};needed=set();todo=[rules[-1][0]]
while todo:
 nm=todo.pop()
 if nm in needed:continue
 needed.add(nm)
 if nm in byname:todo.extend(byname[nm][-1])
if '--all' in sys.argv:needed={r[0]for r in rules}|{r[0]for r in ordered}
rules=[r for r in rules if r[0]in needed];ordered=[r for r in ordered if r[0]in needed]
hypotheses=[nm for nm in hypotheses if nm in needed]
print('compiled',before,'->',len(rules),'reachable nodes;',len(ordered),'bases;',len(hypotheses),'nonanalytic hypotheses;',inlined,'inlined projections',flush=True)
if len(sys.argv)>3 and sys.argv[3]=='--count':sys.exit(0)

assert not hypotheses, "global ledger requires all bases to be proved"
# Parse the existing checked rule syntax into data, and turn each
# local reference into its global chronological index.
ptext=open('pack_lean_rules.py').read()
exec(ptext[ptext.index('arity='):ptext.index('src=open')])
arity['.opening']=2
def ccut(c):
 m,d,u,keep,embed,z=c
 return f'⟨{m},{d},{u},{arr(keep)},{arr(embed)},{arr(z)}⟩'
def cref(r,prior):
 i,f,rev,cut,c=r;idx=globalidx[prior[i]];assert idx<current
 return f'⟨{idx},{arr(f)},{str(bool(rev)).lower()},{"none" if cut is None else "some "+ccut(cut)},{c}⟩'
def cchoice(a,prior):
 tag,*args=a
 if tag=='.direct':
  side,R=args;return f'.direct {str(bool(side)).lower()} {cref(R,prior)}'
 if tag=='.retained':
  idx,side,R=args;return f'.retained {idx} {str(bool(side)).lower()} {cref(R,prior)}'
 assert tag=='.extra';idx,R=args;return f'.extra {idx} {cref(R,prior)}'
def crule(s,prior):
 tag,*a=parse(s)
 if tag=='.key':
  m,e=a;return f'.key {m} {e}'
 if tag=='.wordKey':
  p,m,e=a;return f'.wordKey {arr(p)} {m} {e}'
 if tag=='.phi':
  p,l,u=a;return f'.phi {arr(p)} {l} {u}'
 if tag=='.reference':return '.reference '+cref(a[0],prior)
 if tag in ('.rankTwo','.zero'):return tag
 if tag=='.opening':
  r,path=a;steps=['⟨'+str(x)+','+str(y)+','+arr(f)+'⟩'for x,y,f in path]
  return '.opening '+cref(r,prior)+' ['+', '.join(steps)+']'
 assert tag=='.classFirst';cuts,reps,cls,picks,choices=a
 return '.classFirst '+arr([f'⟨{ccut(C)},{c}⟩'for C,c in cuts])+' '+arr([f'({x},{y})'for x,y in reps])+' '+arr(cls)+' '+arr(picks)+' '+arr([cchoice(m,prior)for m in choices])
def cachedRule(s,prior,P):
 tag,*a=parse(s)
 if tag!='.classFirst':return f'⟨{crule(s,prior)},#[],#[]⟩'
 cuts,reps,cls,picks,choices=a
 newreps=[];newchoices=[];key={}
 for (u,v),r in zip(reps,choices):
  k=tuple(sorted((cls[u],cls[v])))
  if k not in key:key[k]=len(newreps);newreps.append((u,v));newchoices.append(r)
 n=len(cls);newpicks=[]
 for i in range(n):
  for j in range(n):
   k=tuple(sorted((cls[i],cls[j])));idx=key.get(k,0);u,v=newreps[idx]
   flip=not(cls[i]==cls[u] and cls[j]==cls[v]);newpicks.append(2*idx+int(flip))
 ext=[None]*len(cuts)
 for a in newchoices:
  if a[0]=='.extra':
   idx,R=a[1:]
   if ext[idx] is None:ext[idx]=R
 def localchoice(a):
  if a[0]=='.extra':return f'.extra {a[1]} ⟨0,#[],false,none,0⟩'
  return cchoice(a,prior)
 projected=[]
 for C,c in cuts:
  m,d,u,keep,em,z=C
  q=[sum(1<<j for j in range(m)if P[em[i]%n]>>(em[j]%n)&1)for i in range(m)]
  projected.append(arr(q))
 cover=0
 for u,v in newreps:cover|=(1<<(n*cls[u]+cls[v]))|(1<<(n*cls[v]+cls[u]))
 r='.classFirst '+arr([f'⟨{ccut(C)},{c}⟩'for C,c in cuts])+' '+arr([f'({x},{y})'for x,y in newreps])+' '+arr(cls)+' '+arr([cover])+' '+arr([localchoice(a)for a in newchoices])
 return '⟨'+r+','+arr(projected)+','+arr(['none'if a is None else 'some '+cref(a,prior)for a in ext])+'⟩'
C=[];R=[];globalidx={}
def claim(P,k,v):return f'⟨{len(P)},{k-1},{v-1},{arr(P)}⟩'
for nm,P,k,v,tag in ordered:
 globalidx[nm]=len(C);current=len(C);C.append(claim(P,k,v));R.append(cachedRule(analytic(P,k,v),[],P))
for nm,P,k,v,rule,prior in rules:
 globalidx[nm]=len(C);current=len(C);C.append(claim(P,k,v));R.append(cachedRule(rule,prior,P))
N=len(C);width=16;chunk=5
out=['import LookupTree','import CoverageLookupLedger','namespace SelectionProjection.Certificate.CoverageGeneral','open MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
blocks={}
for tag,data,T in [('c',C,'PackedClaim'),('r',R,'ExtraRule')]:
 names=[]
 for i in range(0,N,width):
  nm=f'{tag}block{i//width}';names.append(nm)
  out.append(f'def {nm} : List {T} := ['+',\n'.join(data[i:i+width])+']')
 def trie(a):
  if not a:return '.empty'
  if len(a)==1:return '(.leaf '+a[0]+')'
  return '(.branch '+trie(a[::2])+' '+trie(a[1::2])+')'
 nm=f'{tag}Tree';out.append(f'def {nm} : LookupTree (List {T}) := '+trie(names));blocks[tag]=nm
out.append(f'def C : ClaimLookup := treeBlockLookup {width} {blocks["c"]}')
out.append(f'def R : ℕ → Option ExtraRule := treeBlockLookup {width} {blocks["r"]}')
tree=[]
for i in range(0,N,chunk):
 m=min(chunk,N-i);nm=f'chunk{i//chunk}';tree.append((i,m,nm))
 out.append(f"theorem {nm} : (List.range' {i} {m}).all (checkAt C R) = true := by decide +kernel")
lev=0
while len(tree)>1:
 nxt=[]
 for i in range(0,len(tree),2):
  if i+1==len(tree):nxt.append(tree[i]);continue
  a,m,h=tree[i];b,n,j=tree[i+1];assert a+m==b
  nm=f'glue{lev}_{i//2}';out.append(f"theorem {nm} : (List.range' {a} {m+n}).all (checkAt C R) = true := rangeGlue {h} {j}")
  nxt.append((a,m+n,nm))
 tree=nxt;lev+=1
a,m,h=tree[0];assert a==0 and m==N
out.append(f'theorem finalClaim : ({C[-1]} : PackedClaim).Sound := by')
out.append(f'  exact checkRange_sound C R {N} {h} {N-1} (by decide) _ (by rfl)')
out.append('#print axioms finalClaim\nend SelectionProjection.Certificate.CoverageGeneral')
open(sys.argv[3],'w').write('\n'.join(out)+'\n')
print('global ledger',N,'claims;',len(out),'declarations',flush=True)
