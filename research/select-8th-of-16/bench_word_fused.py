import re,ast
s=open('ProjectionBenchcachedBlock.lean').read()
for mode in ('fused','word','pair'):
 out=['import WordFusedPairs','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000']
 for i in range(24):
  q=re.search(rf'^def a{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',s,re.M)
  p=re.search(rf'^def c{i} : PackedClaim := ⟨(\d+),(\d+),(\d+),#(\[[^\]]*\])⟩$',s,re.M)
  r=re.search(rf'^def R{i} : GeneralRef := (.*)$',s,re.M)
  m,j,w,Q=q.groups();n,k,b,P=p.groups();R=r[1];n,m=int(n),int(m)
  P=ast.literal_eval(P);Q=ast.literal_eval(Q)
  out.append(f'def R{i} : GeneralRef := {R}')
  # Direct actual embedding/permutation reference check, no cut geometry.
  cmd='fusedRenameCheck' if mode=='fused'else ('wordFusedRenameCheck'if mode=='word'else 'wordPairRenameCheck')
  pd='#'+str(P)if mode=='fused'else str(sum(x<<(16*j)for j,x in enumerate(P)))
  qd='#'+str(Q)if mode=='fused'else str(sum(x<<(16*j)for j,x in enumerate(Q)))
  out.append(f'theorem t{i} : {cmd} {n} {m} {pd} {qd} (R{i}.cut.getD ⟨0,0,0,#[],#[],#[]⟩).embed R{i}.permutation R{i}.reverse=true := by decide +kernel')
 out.append('#print axioms t23\nend SelectionProjection.Certificate')
 open(f'WordFusedBench{mode}.lean','w').write('\n'.join(out)+'\n')
