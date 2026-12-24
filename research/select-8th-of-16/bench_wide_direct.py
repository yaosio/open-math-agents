# Reuse the 24 exact projection-reference samples.
s=open('bench_wide_benes.py').read();exec(s[:s.index("for mode in")])
log=5;L=1<<log
assert len(sample)<=L
WP=pack([p for n,m,p,q,S,em,st in sample])
WQ=pack([q for n,m,p,q,S,em,st in sample])
WS=pack([S for n,m,p,q,S,em,st in sample])
WT=pack([(1<<m)-1 for n,m,p,q,S,em,st in sample])
rs=[]
for z in range(7):
 d=sample[0][-1][z][0]
 assert all(x[-1][z][0]==d for x in sample)
 sw=pack([x[-1][z][1]for x in sample]);rs.append(f'({d},0x{sw:x})')
for mode in ('mapped','sets'):
 imp='WideRouteDirect'if mode=='mapped'else 'WideSetRef'
 out=[f'import {imp}','namespace SelectionProjection.Certificate','set_option maxRecDepth 1000000','set_option maxHeartbeats 100000000',
  f'def WP : ℕ := 0x{WP:x}',f'def WQ : ℕ := 0x{WQ:x}',f'def WS : ℕ := 0x{WS:x}',f'def WT : ℕ := 0x{WT:x}',
  'def xs : DirectRoute := ['+',\n'.join(rs)+']',
  f'theorem full : wideDirectInclusionCheck WP WQ WS {log} xs=true := by decide +kernel']
 if mode=='sets':out += [f'theorem hv : xs.all (wideStageValid {log})=true := by decide +kernel',
    f'theorem hr : wideSetRangeCheck WS WT {log} xs=true := by decide +kernel']
 for i,(n,m,p,q,S,em,st)in enumerate(sample):
  st='['+', '.join(f'({a},{b})'for a,b in st)+']'
  out.append(f'theorem exact{i} : laneSlice WP 256 {i}={p} ∧ laneSlice WQ 256 {i}={q} ∧ laneSlice WS 256 {i}={S} ∧ routeLane xs {i}={st} := by decide +kernel')
  stmt=f'benesRefCheck {n} {m} (laneSlice WP 256 {i}) (laneSlice WQ 256 {i}) (laneSlice WS 256 {i}) #{em} (routeLane xs {i})=true'
  if mode=='mapped':out.append(f'theorem t{i} : {stmt} := wideDirectRefCheck (by decide : {i}<2^{log}) (by decide +kernel) full (by decide +kernel)')
  else:out.append(f'theorem t{i} : {stmt} := wideSetRefCheck (by decide : {i}<2^{log}) (by decide) hv hr (by decide +kernel) full (by decide +kernel) (by decide)')
 out.append('#print axioms t23\nend SelectionProjection.Certificate')
 open(f'WideDirectBench{mode}.lean','w').write('\n'.join(out)+'\n')
