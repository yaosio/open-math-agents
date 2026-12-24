# Use the identical first real branch state and group cover from the
# previous GroupedBenchOnegrouped benchmark.
import gzip,json,random
from group_branch_coverage import *
from symmetric_prefix_certificate import cut_data
from benes_route import route,verify,apply_stage
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
G=json.load(gzip.open('median14-globaldom-graph.json.gz','rt'));N={(s,i):R for s,i,R in G['nodes']}
rows=[R for R in N.values() if R['rule'][0]=='branch' and len(R['rule'][1])>=50]
random.Random(16).shuffle(rows)
for R in rows:
 P=tuple(R['P']);k=R['k'];b=R['b'];ms=R['rule'][1];reps=[tuple(m[1:3])for m in ms]
 Cs=[candidate(P,k,b,m,N) for m in ms]
 if all(C is not None and cover(C,reps)>>i&1 for i,C in enumerate(Cs)):break
n=len(P);masks=[cover(C,reps)for C in Cs];rem=(1<<len(reps))-1;groups=[]
while rem:
 j=max(range(len(Cs)),key=lambda j:(masks[j]&rem).bit_count())
 M=masks[j]&rem;assert M;rem^=M;groups.append((Cs[j],[reps[t]for t in bits(M)]))
def rect(s,t):return sum(t<<(16*i)for i in range(16)if s>>i&1)
def pack(xs):return sum(w<<(256*i)for i,w in enumerate(xs))
def word(P):return sum(row<<(16*i)for i,row in enumerate(P))
p=word(P);stages=[];data=[];cuts=[];qs=[]
for C,ps in groups:
 D,U,c,S,X,Y,T,f,rev,r,w=C
 cd,Q,j,cc=cutData(P,D,U,k);assert c==cc;m=len(T)
 actual_rank=m+1-j if rev else j
 q=(m,actual_rank-1,w-1,word(T))
 if q not in qs:qs.append(q)
 qid=qs.index(q)
 orient=below(T) if rev else T;qw=word(orient)
 em=list(bits(S));perm=[None]*16
 for x,y in zip(em,f):perm[x]=y
 unused=[t for t in range(16)if t not in f]
 for x in range(16):
  if perm[x]is None:perm[x]=unused.pop(0)
 rs=route(perm);verify(perm,rs);assert len(rs)==7
 ext=sum(1<<(16*x+y)for x in range(n)for y in range(n)if x!=y and eligible(x,y,D,U,S,X,Y))
 cut=(cd,c,S,ext)
 if cut not in cuts:cuts.append(cut)
 cutid=cuts.index(cut)
 # full 16x16 permuted target, including deleted positions (zero padding)
 qrows=list(orient)+[0]*(16-m)
 W=sum(1<<(16*x+y)for x in range(16)for y in range(16)if qrows[perm[x]]>>perm[y]&1)
 A=p&rect(S,S);assert A&W==A
 Wr=word(below(tuple((W>>(16*i))&65535 for i in range(16))))
 cov=((W|Wr)&rect(S,S))|ext
 data.append(dict(qid=qid,cutid=cutid,m=m,rev=rev,p=p,qw=qw,S=S,WT=(1<<m)-1,extra=ext,W=W,cov=cov,rs=rs,ps=ps))
log=(len(data)-1).bit_length()
for z in range(7):
 stages.append((data[0]['rs'][z][0],pack([g['rs'][z][1]for g in data])))
out=['import WideBatchGroup','namespace SelectionProjection.Certificate',
 'set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
out.append('def B : WideBatch := ⟨'+str(log)+','+','.join('0x'+format(pack([g[key]for g in data]),'x')for key in ('p','qw','S','WT','extra'))+
 ',['+', '.join(f'({d},0x{S:x})'for d,S in stages)+'],0x'+format(pack([g['W']for g in data]),'x')+',0x'+format(pack([g['cov']for g in data]),'x')+'⟩')
out.append('theorem hB : B.check=true := by decide +kernel')
for i,q in enumerate(qs):
 out.append(f'def q{i} : WordClaim := ⟨{q[0]},{q[1]},{q[2]},{q[3]}⟩')
for i,(cd,c,S,ext)in enumerate(cuts):
 out.append(f'def cut{i} : WordCut := ⟨{cd},{c},{S},{ext}⟩')
 out.append(f'theorem hcut{i} : wordCutCheck {n} {p} {k-1} {b} cut{i}=true := by decide +kernel')
for i,g in enumerate(data):
 qid,cutid=g['qid'],g['cutid'];rev=str(g['rev']).lower()
 out.append(f'''theorem group{i} (hq : q{qid}.Sound) (u v : Fin {n}) (hne:u≠v)
    (hc:(laneSlice B.coverage 256 {i}).testBit (16*u.val+v.val)=true) :
    ∀ a t:Tree {n}, ¬ selectsWithin (.cmp u v a t) (rel (wordMatrix {n} {p})) {k-1} {b} := by
  exact wideBatchGroup_sound (B:=B) (q:=q{qid}) (G:=cut{cutid}) (rev:={rev})
    hB hcut{cutid} (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hq (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hne hc''')
 Bp=below(P);cls0=[(P[x],Bp[x])for x in range(n)]
cl=[cls0.index(x)for x in cls0];covermask=0
for x,y in reps:covermask|=(1<<(n*cl[x]+cl[y]))|(1<<(n*cl[y]+cl[x]))
out.append(f'def cls : Fin {n} →Fin {n} := fun i=>⟨({arr(cl)} : Array ℕ)[i.val]!%{n},Nat.mod_lt _ (by decide)⟩')
out.append('def words : List ℕ := ['+', '.join(f'laneSlice B.coverage 256 {i}'for i in range(len(data)))+']')
out.append(f'def reps : List (Fin {n}×Fin {n}) := ['+', '.join(f'({x},{y})'for x,y in reps)+']')
hs=' '.join(f'(h{i}:q{i}.Sound)'for i in range(len(qs)))
out.append(f'theorem final {hs} : Hard (wordMatrix {n} {p}) {k-1} {b} := by')
out.append(f'  apply wordUnionCoverageCheck_sound (words:=words) (reps:=reps) (cls:=cls) (cover:={covermask}) (b:={b-1})')
out.append('  · intro w hw u v hne hb\n    simp only [words,List.mem_cons,List.mem_nil_iff,or_false] at hw\n    rcases hw with '+'|'.join('rfl'for _ in data))
for i,g in enumerate(data):out.append(f'    · exact group{i} h{g["qid"]} u v hne hb')
out.append('  · decide +kernel')
out.append('#print axioms final\nend SelectionProjection.Certificate')
open('WideGroupBench.lean','w').write('\n'.join(out)+'\n')
print('queries',len(reps),'groups',len(groups),'cuts',len(cuts),'claims',len(qs),'bytes',len('\n'.join(out)))
