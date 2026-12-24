"""Conditional microbenchmarks of actual direct projection certificates.
All variants receive identical data and one already-proven referenced
claim as a hypothesis. Measure checker overhead, not complete proof."""
import json,gzip,random,sys,collections
from projection_bound import below,bits,induced
from disk_oracle import normalize
from chronological_dominance import inclusion
from symmetric_prefix_certificate import cut_data
s=open('emit_root_skeleton.py').read();exec(s[s.index('def arr('):s.index('external=[]')])
M=json.load(gzip.open('median14-globaldom-graph.json.gz','rt'))
prior={(sid,i):(tuple(r['P']),r['k'],r['b']+1)for sid,i,r in M['nodes']};del M
rows=[]
for l in open('root-lower-assembled.jsonl'):
 sid,i,r=json.loads(l);P=tuple(r['P']);k=r['k'];v=r['b']+1
 prior[sid,i]=(P,k,v)
 if r['rule'][0]=='project'and len(P)>=11:rows.append((P,k,v,r['rule']))
rng=random.Random(16);rng.shuffle(rows);samples=[]
for P,k,v,rule in rows:
 D,U,c,rr=rule[1:]
 if rr[0]=='base':_,_,Q,j,w=rr;Q=tuple(Q)
 else:Q,j,w=prior[tuple(rr[1:])]
 Q,j=normalize(Q,j);n=len(P);S=((1<<n)-1)&~(D|U);q=induced(P,S);h=k-D.bit_count();B=below(q)
 D2=sum(1<<i for i in range(len(q))if q[i].bit_count()>len(q)-h)
 U2=sum(1<<i for i in range(len(q))if B[i].bit_count()>=h)
 em=list(bits(S));D|=sum(1<<em[x]for x in bits(D2));U|=sum(1<<em[x]for x in bits(U2))
 try:C,q,h,cc=cutData(P,D,U,k)
 except AssertionError:continue
 if cc<c or len(q)!=len(Q)or w<v-c:continue
 rev=h!=j
 if rev and h+j!=len(q)+1:continue
 f=inclusion(below(q)if rev else q,Q)
 if f is None and h+j==len(q)+1:rev=not rev;f=inclusion(below(q)if rev else q,Q)
 if f is None:continue
 R=f'⟨0,{arr(f)},{str(rev).lower()},some {C},{c}⟩'
 samples.append((P,k,v,Q,j,w,R,q))
 if len(samples)==24:break
print('samples',len(samples))
for mode in ['nat','block','cachedBlock']:
 out=['import CachedBlockReference','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
 for i,(P,k,v,Q,j,w,R,q)in enumerate(samples):
  out.append(f'def a{i} : PackedClaim := ⟨{len(Q)},{j-1},{w-1},{arr(Q)}⟩')
  out.append(f'def c{i} : PackedClaim := ⟨{len(P)},{k-1},{v-1},{arr(P)}⟩')
  out.append(f'def L{i} : ClaimLookup := fun j => if j=0 then some a{i} else none')
  out.append(f'def R{i} : GeneralRef := {R}')
  check='cachedBlockRefCheckL_sound'if mode=='cachedBlock'else mode+'GeneralRefCheckL_sound'
  arg=f' (Q:={arr(q)})'if mode=='cachedBlock'else ''
  out.append(f'''theorem t{i} (ha : a{i}.Sound) : c{i}.Sound := by
  apply {check} (lookup:=L{i}) (n:=c{i}.n) (P:=c{i}.rows){arg} (R:=R{i})
  · intro j q h
    by_cases h0:j=0
    · simp [L{i},h0] at h
      subst q
      exact ha
    · simp [L{i},h0] at h
  · decide +kernel''')
 out.append(f'#print axioms t{len(samples)-1}\nend SelectionProjection.Certificate')
 open(f'ProjectionBench{mode}.lean','w').write('\n'.join(out)+'\n')
