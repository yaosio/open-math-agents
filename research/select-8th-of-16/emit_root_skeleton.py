"""Compile actual one-comparison root certificate in Lean, with explicit
assumptions for its still-unproved lower subcontracts. The root checker
exercises real 16-key tight-cut and representative logic, not a toy model.
The final theorem is conditional and not represented as full solution."""
import json
from projection_bound import below,bits,add,induced
from disk_oracle import normalize
from symmetric_prefix_certificate import cut_data
from itertools import combinations
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def incl(p,q):
 n=len(p);B=below(p);C=below(q);d=[(p[i].bit_count(),B[i].bit_count())for i in range(n)];e=[(q[i].bit_count(),C[i].bit_count())for i in range(n)]
 cand=[[j for j in range(n)if d[i][0]<=e[j][0] and d[i][1]<=e[j][1]]for i in range(n)]
 if any(not xs for xs in cand):return
 order=sorted(range(n),key=lambda i:len(cand[i]));f=[-1]*n
 def go(z,used):
  if z==n:return True
  i=order[z]
  for j in cand[i]:
   if used>>j&1:continue
   if any(f[u]>=0 and ((p[i]>>u&1 and not(q[j]>>f[u]&1))or(p[u]>>i&1 and not(q[f[u]]>>j&1)))for u in order[:z]):continue
   f[i]=j
   if go(z+1,used|(1<<j)):return True
   f[i]=-1
  return False
 if go(0,0):return f
def cutData(p,D,U,k):
 n=len(p);S,k2,X,Y,c,Q=cut_data(p,D,U,k);B=below(p);em=list(bits(S));m=len(em);ke=[em.index(x)if x in em else m for x in range(n)]
 # X maximal in D; Y minimal in U, so a single topological z makes
 # all eligible same-block extra comparisons have wasted orientation.
 def cat(i):
  if D>>i&1:return 1 if X>>i&1 else 0
  if U>>i&1:return 3 if Y>>i&1 else 4
  return 2
 order=sorted(range(n),key=lambda x:(cat(x),B[x].bit_count(),x));z=[order.index(x)for x in range(n)]
 assert all(z[x]<z[y]for x,m in enumerate(p)for y in bits(m))
 return f'⟨{len(em)},{D},{U},{arr(ke)},{arr(em)},{arr(z)}⟩',Q,k2,c
external=[];lookup={};proofs=[]
def assume(p,k,v):
 q,h=normalize(tuple(p),k)
 key=(q,h,v)
 if key not in lookup:lookup[key]=len(external);external.append(key)
 return ('a',lookup[key])
def ref(p,k,v,target,prior):
 if target[0]=='a':q,h,w=external[target[1]]
 else:q,h,w=proofs[target[1]][:3]
 n=len(p);D=sum(1<<i for i in range(n)if p[i].bit_count()>n-k)
 U=sum(1<<i for i in range(n)if below(p)[i].bit_count()>=k)
 cut='none';s=p;l=k
 if D|U:
  C,s,l,c=cutData(p,D,U,k);cut=f'some {C}'
 assert len(s)==len(q) and w>=v
 rev=l!=h
 assert not rev or l==len(q)+1-h
 f=incl(below(s)if rev else s,q)
 if f is None:
  assert l==len(q)+1-h;rev=not rev;f=incl(below(s)if rev else s,q)
 assert f is not None
 if target not in prior:prior.append(target)
 return f'⟨{prior.index(target)},{arr(f)},{str(rev).lower()},{cut},0⟩'
d=json.load(open('prefix-case-1-no.json'));A=d['nodes'];mapid={}
def make(i):
 if i in mapid:return mapid[i]
 r=A[i];p=tuple(r['P']);k=r['k'];b=r['b'];n=len(p);v=b+1
 if r.get('terminal'):
  assert r['terminal'][0]=='known'
  tid=assume(p,k,v);mapid[i]=tid;return tid
 # direct children first so proofs are chronological
 for rr in r['rejects']:
  if rr[2]>=0:make(rr[3])
 prior=[];cuts=[];cutmap={};reps=[];choices=[];mapping={};pick=[0]*(n*n)
 B=below(p);classes=[(p[i],B[i])for i in range(n)]
 for a,c,dr,j,*w in r['rejects']:
  for x,y,flip in [(a,c,False),(c,a,True)]:
   typ=(classes[x],classes[y])
   if typ in mapping:continue
   if dr>=0:
    child=add(p,a,c)if dr==0 else add(p,c,a)
    rr=ref(child,k,b,mapid[j],prior)
    choice=f'.direct {str((dr==0)!=flip).lower()} {rr}'
   else:
    D,U,charge,lower,kind,side,h=w
    C,Q,k2,c0=cutData(p,D,U,k);assert c0==charge and lower+charge==b
    key=(D,U,charge)
    if key not in cutmap:cutmap[key]=len(cuts);cuts.append(f'⟨{C},{charge}⟩')
    ci=cutmap[key]
    if kind==1:
     target=assume(Q,k2,lower);rr=ref(Q,k2,lower,target,prior)
     choice=f'.extra {ci} {rr}'
    else:
     em=list(bits(((1<<n)-1)&~(D|U)));aa,cc=em.index(a),em.index(c)
     child=add(Q,aa,cc)if side==0 else add(Q,cc,aa)
     target=assume(child,k2,lower);rr=ref(child,k2,lower,target,prior)
     choice=f'.retained {ci} {str((side==0)!=flip).lower()} {rr}'
   mapping[typ]=len(reps);reps.append(f'({x},{y})');choices.append(choice)
 for x,y in combinations(range(n),2):
  if (p[x]|B[x])>>y&1:continue
  pick[x*n+y]=mapping[classes[x],classes[y]];pick[y*n+x]=mapping[classes[y],classes[x]]
 rule=f'.cachedFirst {arr(cuts)} {arr(reps)} {arr(pick)} {arr(choices)}'
 tid=('p',len(proofs));proofs.append((p,k,v,rule,prior));mapid[i]=tid;return tid
root=make(d['root'])
def name(t):return f'{t[0]}{t[1]}'
o=['import PackedGeneralRules','import StatementBridge','namespace SelectionProjection.Certificate.General','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
for j,(p,k,v) in enumerate(external):o.append(f'def a{j} : PackedClaim := ⟨{len(p)},{k-1},{v-1},{arr(p)}⟩')
o.append(f'def assumptions : Array PackedClaim := {arr([f"a{j}"for j in range(len(external))])}')
for j,(p,k,v,rule,prior) in enumerate(proofs):
 o.append(f'def c{j} : PackedClaim := ⟨{len(p)},{k-1},{v-1},{arr(p)}⟩')
 o.append(f'theorem p{j} (H : ∀ q ∈ assumptions, q.Sound) : c{j}.Sound := by')
 names=[f'a{i}'if t=='a'else f'c{i}'for t,i in prior]
 o.append(f'  apply step_sound {arr(names)} c{j} ({rule})')
 o.append('  · intro q hq')
 o.append('    have hh : '+' ∨ '.join('q = '+t for t in names)+' := by simpa using hq')
 o.append('    rcases hh with '+'|'.join('rfl'for _ in prior))
 for t,i in prior:
  if t=='a':o.append(f'    · exact H a{i} (Array.mem_iff_getElem?.mpr ⟨{i},by rfl⟩)')
  else:o.append(f'    · exact p{i} H')
 o.append('  · decide +kernel')
o.append(f'theorem no28_conditional (H : ∀ q ∈ assumptions, q.Sound) :\n  ¬ ∃ t : LTSSelect16Statement.Tree, t.Selects8 ∧ t.depth ≤ 28 := by\n  apply LTSSelect16Statement.no_28_if_pair_no27\n  have hs := p{root[1]} H\n  exact noSelection_weaken (fun i j h => by\n    rcases h with h | ⟨rfl,rfl⟩\n    · exact False.elim h\n    · rfl) hs\n#print axioms no28_conditional\nend SelectionProjection.Certificate.General')
open('RootSkeleton.lean','w').write('\n\n'.join(o)+'\n')
print('actual root skeleton',len(proofs),'nodes;',len(external),'explicit external lower claims')
