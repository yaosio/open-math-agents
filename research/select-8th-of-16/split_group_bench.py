import re,sys
for mode in ('grouped','single'):
 s=open('GroupedBenchOne'+mode+'.lean').read().replace('import GroupedCoverage','import GroupedSplit')
 start=s.index('def G0 :');end=s.index('def cl0',start)
 # each group emitted as a separate line; bracket delimiters around list.
 ls=s[start:end].splitlines();n=int(re.search(r'CoveredGroup (\d+)',ls[0])[1])
 gs=[ls[0].split(':= [',1)[1].rstrip(',')]+[x.rstrip(',')for x in ls[1:-1]]+[ls[-1][:-1]]
 defs=[f'def g{i} : CoveredGroup {n} := {g}'for i,g in enumerate(gs)]
 ids=[f'g{i}'for i in range(len(gs))]
 defs.append(f'def G0 : List (CoveredGroup {n}) := ['+', '.join(ids)+']')
 # Extract exact k and b from generated statement.
 k,b=map(int,re.search(r': Hard \(decode \d+ P0\) (\d+) (\d+)',s).groups())
 for i in range(len(gs)):
  defs.append(f'theorem gc{i} : coveredGroupCheck L0 P0 {k} {b} g{i}=true := by decide +kernel')
 defs.append(f'theorem gac : G0.all (coveredGroupCheck L0 P0 {k} {b})=true := by\n  simp only [G0,List.all_cons,List.all_nil,'+', '.join('gc'+str(i)for i in range(len(gs)))+',Bool.true_and]')
 s=s[:start]+'\n'.join(defs)+'\n'+s[end:]
 s=s.replace('groupedCoverageCheck_sound hp','groupedSplit_sound hp').replace('(by decide +kernel)\n#print','gac (by decide +kernel)\n#print')
 open('GroupedBenchSplit'+mode+'.lean','w').write(s)
