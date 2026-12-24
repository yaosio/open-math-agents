"""Compile a chronological graph to checked Lean local proof nodes.
The first pass treats the remaining nonanalytic base contracts as
explicit hypotheses, not axioms. The same emitter can replace them
by named proofs as each dependency is discharged.
"""
import json,gzip,sys,collections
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
out=['import CheckedClaimArray','import StatementBridge','namespace SelectionProjection.Certificate.MaskGeneral','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
def decl(nm,P,k,v):out.append(f'def {nm} : PackedClaim := ⟨{len(P)},{k-1},{v-1},{arr(P)}⟩')
for nm,P,k,v,tag in ordered:decl(nm,P,k,v)
has_hypotheses=bool(hypotheses)
if has_hypotheses:out.append('def assumptions : Array PackedClaim := '+arr(hypotheses))
for nm,P,k,v,tag in ordered:
 if tag not in ('static','extreme'):continue
 out.append(f'theorem h{nm} : {nm}.Sound := by\n  apply step_sound #[] {nm} ({analytic(P,k,v)}) (by simp)\n  decide +kernel')
for nm,P,k,v,rule,prior in rules:
 decl(nm,P,k,v)
 out.append(f'theorem h{nm}'+(' (H : ∀ q ∈ assumptions, q.Sound)' if has_hypotheses else '')+f' : {nm}.Sound := by')
 xs=[]
 for t in prior:
  proof=f'H {t} (Array.mem_iff_getElem?.mpr ⟨{hypotheses.index(t)},by rfl⟩)'if t in hypotheses else f'h{t}'+(' H'if has_hypotheses and t.startswith('c')else '')
  xs.append(f'⟨{t},{proof}⟩')
 out.append(f'  apply checkedStepExplicit {arr(xs)} {arr(prior)} {nm} ({rule}) (by simp [CheckedClaim.claims])')
 out.append('  decide +kernel')
out.append(f'#print axioms h{rules[-1][0]}\nend SelectionProjection.Certificate.MaskGeneral')
open(sys.argv[3] if len(sys.argv)>3 else 'MinimalGraph.lean','w').write('\n'.join(out)+'\n')
