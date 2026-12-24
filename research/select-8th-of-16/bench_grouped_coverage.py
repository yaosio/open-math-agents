import json,gzip,random
from group_branch_coverage import *
from symmetric_prefix_certificate import cut_data
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
G=json.load(gzip.open('median14-globaldom-graph.json.gz','rt'));N={(s,i):R for s,i,R in G['nodes']}
rows=[R for R in N.values() if R['rule'][0]=='branch' and len(R['rule'][1])>=50]
random.Random(16).shuffle(rows)
sample=[]
for R in rows:
 P=tuple(R['P']);k=R['k'];b=R['b'];ms=R['rule'][1];reps=[m[1:3]for m in ms]
 Cs=[candidate(P,k,b,m,N) for m in ms]
 if any(C is None or not (cover(C,reps)>>i&1) for i,C in enumerate(Cs)):continue
 sample.append((R,Cs))
 if len(sample)==6:break
assert sample
for mode in ['single','grouped']:
 out=['import GroupedCoverage','namespace SelectionProjection.Certificate',
 'set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
 counts=collections.Counter()
 for i,(R,Cs)in enumerate(sample):
  P=tuple(R['P']);k=R['k'];b=R['b'];n=len(P);reps=[tuple(m[1:3])for m in R['rule'][1]]
  if mode=='single':groups=[(C,[reps[j]])for j,C in enumerate(Cs)]
  else:
   masks=[cover(C,reps)for C in Cs];rem=(1<<len(reps))-1;groups=[]
   while rem:
    j=max(range(len(Cs)),key=lambda j:(masks[j]&rem).bit_count());M=masks[j]&rem
    assert M;rem^=M;groups.append((Cs[j],[reps[t]for t in bits(M)]))
  claims=[];gs=[]
  for C,ps in groups:
   D,U,c,S,X,Y,T,f,rev,r,w=C
   cd,Q,j,cc=cutData(P,D,U,k);assert c==cc
   j2=len(T)+1-j if rev else j
   claim=(T,j2,w)
   if claim not in claims:claims.append(claim)
   ref=f'⟨{claims.index(claim)},{arr(f)},{str(rev).lower()},none,0⟩'
   gs.append(f'⟨⟨{cd},{c},{ref}⟩,['+', '.join(f'({x},{y})'for x,y in ps)+']⟩')
  B=below(P);classes=[(P[x],B[x])for x in range(n)];cl=[classes.index(c)for c in classes]
  covermask=0
  for x,y in reps:covermask|=(1<<(n*cl[x]+cl[y]))|(1<<(n*cl[y]+cl[x]))
  out+=[f'def P{i} : Array ℕ := {arr(P)}',
     f'def Q{i} : Array PackedClaim := '+arr([f'⟨{len(T)},{j-1},{w-1},{arr(T)}⟩'for T,j,w in claims]),
     f'def L{i} : ClaimLookup := fun j=>Q{i}[j]?',
     f'def G{i} : List (CoveredGroup {n}) := ['+',\n'.join(gs)+']',
     f'def cl{i} : Fin {n}→Fin {n} := fun j=> ⟨({arr(cl)} : Array ℕ)[j.val]!%{n},Nat.mod_lt _ (by decide)⟩',
     f'theorem t{i} (hp:LookupSound L{i}) : Hard (decode {n} P{i}) {k-1} {b} := groupedCoverageCheck_sound hp (groups:=G{i}) (cls:=cl{i}) (cover:={covermask}) (b:={b-1}) (by decide +kernel)']
  counts['groups']+=len(groups);counts['queries']+=len(reps)
 out.append(f'#print axioms t{len(sample)-1}\nend SelectionProjection.Certificate')
 open(f'GroupedBench{mode}.lean','w').write('\n'.join(out)+'\n')
 print(mode,counts)
