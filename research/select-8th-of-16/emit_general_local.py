"""Translate actual mixed-rank proof DAG to a kernel-checkable packed
ledger. All renamings, rank cuts, costs, and twin mappings are checked.
The generated proof does not import the numerical reference corpus."""
import sys
from projection_bound import below,bits,induced,static
from itertools import combinations
def arr(xs):return '#['+', '.join(map(str,xs))+']'
def incl(p,q):
 n=len(p);B=below(p);C=below(q);d=[(p[i].bit_count(),B[i].bit_count())for i in range(n)];e=[(q[i].bit_count(),C[i].bit_count())for i in range(n)]
 cand=[[j for j in range(n)if d[i][0]<=e[j][0] and d[i][1]<=e[j][1]]for i in range(n)]
 if any(not a for a in cand):return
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
def read(path):
 rows=[]
 for l in open(path):
  a=l.split();i,n,k,v=map(int,a[:4]);p=tuple(map(int,a[4:4+n]));tag=a[4+n];ex=list(map(int,a[5+n:]));assert i==len(rows)
  rows.append((n,k,v,p,tag,ex))
 return rows
rows=read(sys.argv[1])
N=min(len(rows),int(sys.argv[2]));chunk=int(sys.argv[3])
def ref(p,k,v,j,D=0,U=0,c=0):
 n=len(p);S=((1<<n)-1)&~(D|U);q=induced(p,S);h=k-D.bit_count()
 # Match ordinary rank reduction after explicit projection, merging both cuts.
 B=below(q);D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-h)
 U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=h)
 assert not D2&U2
 em=list(bits(S));D|=sum(1<<em[x] for x in bits(D2));U|=sum(1<<em[x] for x in bits(U2))
 S=((1<<n)-1)&~(D|U);q=induced(p,S);h=k-D.bit_count()
 m,l,w,r,*_=rows[j]
 assert m==len(q) and w>=v-c
 rev=False
 if h!=l:assert h==m+1-l;rev=True
 qq=below(q)if rev else q
 f=incl(qq,r)
 if f is None:
  assert h==m+1-l and h==l
  rev=not rev;f=incl(below(q)if rev else q,r)
 assert f is not None,(p,k,v,j,D,U,c,q,r)
 assert D&U==0 and all(below(p)[x]&~D==0 for x in bits(D))and all(p[x]&~U==0 for x in bits(U))
 assert c<=sum(not(p[x]&~U)for x in bits(D))+sum(not(below(p)[x]&~D)for x in bits(U))
 cut='none'
 if D|U:
  em=list(bits(S));ke=[em.index(x) if x in em else m for x in range(n)]
  order=sorted(range(n),key=lambda x:(below(p)[x].bit_count(),x))
  z=[order.index(x)for x in range(n)]
  cut=f'some ⟨{m},{D},{U},{arr(ke)},{arr(em)},{arr(z)}⟩'
 return f'⟨{local_index[j]},{arr(f)},{str(rev).lower()},{cut},{c}⟩'
def staticrule(p,k,v):
 n=len(p);B=below(p);full=(1<<n)-1;lower=[];upper=[]
 for L in range(full+1):
  if L.bit_count() not in (k-1,k) or any(B[i]&~L for i in bits(L)):continue
  if L.bit_count()==k:upper.append(L);continue
  lower.append(L);mins=[i for i in bits(full^L)if not B[i]&~L]
  for e in mins:
   A=L|1<<e
   if len(mins)-1+sum(not(p[i]&A)for i in bits(A))-1>=v:return f'.key {L} {e}'
 # Keep only the highest-weight ideals needed to exceed 2^(v-1).
 weights=[]
 for L in lower:
  b=sum(not(B[i]&~L) for i in bits(full^L))-1
  w=2**b-b-1
  if w:weights.append((w,0,L))
 for A in upper:
  a=sum(not(p[i]&A) for i in bits(A))-1
  weights.append((2**a,1,A))
 total=0;lo=[];hi=[]
 for w,t,mask in sorted(weights,reverse=True):
  total+=w;(hi if t else lo).append(mask)
  if total>2**(v-1):break
 assert total>2**(v-1),(p,k,v,total)
 return f'.phi {arr(B)} {sorted(lo)} {sorted(hi)}' 
def rule(i,row):
 n,k,v,p,tag,ex=row
 if tag=='S':return staticrule(p,k,v)
 if tag=='Z':return '.zero'
 if tag=='E':
  if k==2:return '.rankTwo'
  assert k==1;return f'.key 0 {next(i for i in range(n)if not below(p)[i])}'
 if tag=='P':
  D,U,c,j=ex;assert j<i
  return '.reference '+ref(p,k,v,j,D,U,c)
 assert tag=='B'
 m,*rs=ex
 B=below(p);cl=[(p[x],B[x])for x in range(n)]
 reps=[];choices=[];mapping={};picks=[0]*(n*n)
 from projection_bound import add
 for a,b,side,j in zip(*[iter(rs)]*4):
  assert j<i
  hard=add(p,a,b)if side==0 else add(p,b,a)
  r=ref(hard,k,v-1,j)
  for x,y,sd in ((a,b,side==0),(b,a,side!=0)):
   key=(cl[x],cl[y])
   if key not in mapping:
    mapping[key]=len(reps);reps.append(f'({x},{y})');choices.append(f'({str(sd).lower()},{r})')
 for a in range(n):
  for b in range(n):
   if a!=b and not((p[a]|B[a])>>b&1):picks[a*n+b]=mapping[cl[a],cl[b]]
 return f'.twinBranch {arr(reps)} {arr(picks)} {arr(choices)}'
o=['import PackedGeneralRules','namespace SelectionProjection.Certificate.General','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
for i,row in enumerate(rows[:N]):
 n,k,v,p,tag,ex=row
 dependencies=[]
 if tag=='P':dependencies=[ex[3]]
 elif tag=='B':dependencies=sorted(set(ex[4::4]))
 local_index={j:a for a,j in enumerate(dependencies)}
 rr=rule(i,row)
 o.append(f'def c{i} : PackedClaim := ⟨{n},{k-1},{v-1},{arr(p)}⟩')
 o.append(f'theorem h{i} : c{i}.Sound := by')
 if tag=='S':
  if rr.startswith('.key'):
   _,mask,e=rr.split()
   o.append(f'  apply fastKeyCheck_sound (mask:={mask}) (e:=(⟨{e},by decide⟩ : Fin {n}))\n  decide +kernel')
  else:
   o.append(f'  apply step_sound #[] c{i} ({rr}) (by simp)\n  decide +kernel')
 elif tag in ('E','Z'):
  o.append(f'  apply step_sound #[] c{i} ({rr}) (by simp)\n  decide +kernel')
 else:
  o.append(f'  apply step_sound {arr([f"c{j}"for j in dependencies])} c{i} ({rr})')
  o.append('  · intro q hq')
  o.append('    have hh : '+ ' ∨ '.join(f'q = c{j}' for j in dependencies)+' := by simpa using hq')
  if len(dependencies)==1:o.append(f'    rw [hh]; exact h{dependencies[0]}')  # replaced below if orientation issue
  else:
   o.append('    rcases hh with '+ '|'.join('rfl'for _ in dependencies))
   for j in dependencies:o.append(f'    · exact h{j}')
  o.append('  · decide +kernel')
o.append(f'#print axioms h{N-1}\nend SelectionProjection.Certificate.General')
open(f'GeneralLocal{N}.lean','w').write('\n\n'.join(o)+'\n')
print('generated',N,'local proof nodes')
