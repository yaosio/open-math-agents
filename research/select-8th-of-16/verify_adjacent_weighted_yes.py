"""Independent constructive replay for the contracted two-key block.
Ordinary-upper anchors are recursively replayed as in the gate verifier;
the adjacent rank completion bound is recomputed by exhaustive subsets,
independent of the native solver's ideal traversal and normalization."""
from pathlib import Path
s=Path('verify_gate_yes_recursive.py').read_text()
exec(s[:s.index('# Reuse the independent')].replace("marked14-gate-dependencies.json","adjacent-weighted15-dependencies.json"))
from itertools import combinations
s=Path('verify_multi_yes.py').read_text()
exec(s[s.index('def colored_iso('):s.index('def upper(')])
def wt(s,m):return s.bit_count()+bool(s&m)
def norm(P,k,m,b):
 B=below(P);n=len(P);keep=[];newm=0;newk=k
 for i in range(n):
  # Last possible weighted rank is total size minus strict successors.
  if n+bool(m)-wt(P[i],m)<k:newk-=1+bool(m>>i&1)
  elif wt(B[i],m)>=k:continue
  else:
   if m>>i&1:newm=1<<len(keep)
   keep.append(i)
 Q=tuple(sum(1<<j for j,x in enumerate(keep)if P[i]>>x&1)for i in keep)
 if not newm and newk>len(Q)+1-newk:Q=below(Q);newk=len(Q)+1-newk
 return Q,newk,newm,b
def wsolved(P,k,m):
 B=below(P)
 for x in range(len(P)):
  if (P[x]|B[x]).bit_count()==len(P)-1 and wt(B[x],m)<k<=wt(B[x],m)+1+bool(m>>x&1):
   return True
 return False
def neighbor_extra(P,rank,m,successor):
 n=len(P);B=below(P);F=(1<<n)-1;worst=0
 for L0 in combinations(range(n),rank-1):
  L=sum(1<<i for i in L0);R=F^L
  if any(B[i]&R for i in L0):continue
  for x in bits(R):
   if B[x]&R:continue
   side=R^(1<<x) if successor else L
   if not (side&m):continue
   c=sum(not (side&(B[i] if successor else P[i]))for i in bits(side))
   assert c>=1
   worst=max(worst,c-1)
 return worst
def upper_witness(P,k,m,b):
 if wsolved(P,k,m):return 'weighted solved'
 if not m:return 'ordinary upper' if has_upper(P,k,b)else None
 for r,succ in ((k-1,True),(k,False)):
  if not 1<=r<=len(P):continue
  e=neighbor_extra(P,r,m,succ)
  if has_upper(P,r,b-e):
   return 'ordinary rank plus neighbor'
 return None
done=set();active=set();types=collections.Counter()
def verify(i):
 assert 0<=i<len(A)
 if i in done:return
 assert i not in active;active.add(i)
 P,k,m,b=row(i);n=len(P)
 assert b>=0 and 1<=k<=n+bool(m) and m<1<<n and m.bit_count()<=1
 assert all(P[x]>>x&1==0 and all(P[y]&~P[x]==0 for y in bits(P[x]))for x in range(n))
 assert norm(P,k,m,b)==(P,k,m,b),(i,row(i),norm(P,k,m,b))
 a=A[i]
 if 'pair' in a:
  x,y=a['pair'];assert x!=y and not ((P[x]>>y&1)or(P[y]>>x&1))
  for u,v,j in [(x,y,a['children'][0]),(y,x,a['children'][1])]:
   S=norm(add(P,u,v),k,m,b-1)
   assert same(S,row(j)),(i,j,S,row(j))
   verify(j)
  types['joins']+=1
 else:
  reason=upper_witness(P,k,m,b)
  assert reason is not None,(i,row(i))
  types[reason]+=1
 active.remove(i);done.add(i)
root=D['root'];n,k,m,b=map(int,sys.argv[2:6]);assert same(row(root),norm((0,)*n,k,m,b))
verify(root);assert len(done)==len(A)
print('VERIFIED conditional weighted upper certificate',len(done),dict(types), 'root',row(root))
print('Replayed checkpoint evidence',len(ordinary_done),dict(stats),'source files',len(source_cache))
print('Checkpoint sources:',sorted(source_cache))
if not compact.exists():
 out={}
 for filename in sorted({f for f,i in ordinary_done}):
  rows,_=source_cache[filename]
  ids=sorted(i for f,i in ordinary_done if f==filename)
  remap={i:j for j,i in enumerate(ids)}
  new=[]
  for i in ids:
   row0=dict(rows[i])
   if 'children' in row0:row0['children']=[remap[j] for j in row0['children']]
   new.append(row0)
  out[filename]=new
 compact.write_text(json.dumps(out,separators=(',',':')))
