"""Split the exact conditional checker into independent local Lean replay modules.
Not suitable as a single official LTS proof; useful to verify all theorem pieces."""
from pathlib import Path
p=Path('intcomplexity/lean');d=p/'unified-tree-modules';d.mkdir(exist_ok=True)
s=(p/'UnifiedConcreteTreeFastFull.lean').read_text()
a=s.index('lemma sp0 :');b=s.index('lemma sparseBlocks :')
(d/'TreeFastBase.lean').write_text(s[:a]+'end UnifiedConcrete\n')
imports=[]
for t,count,width,check in [('sp',151,38,'checkSparseBlock'),('fp',216,54,'checkFamilyBlock')]:
 for j in range(0,count,width):
  name=f'TreeFast{t.upper()}{j//width}'
  imports.append(name)
  content='import TreeFastBase\nnamespace UnifiedConcrete\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
  for k in range(j,min(j+width,count)):
   content+=f'lemma {t}{k} : {check} {k}=true := by decide +kernel\n'
   if k%8==0:content+=f'#check {t}{k}\n'
  content+='end UnifiedConcrete\n'
  (d/f'{name}.lean').write_text(content)
root=''.join('import '+x+'\n' for x in imports)+'namespace UnifiedConcrete\nopen Mathoverflow75792 UnifiedRows UnifiedCertificate FamilyMask FamilyFactor FamilyCompact FamilyShape FamilyWord AuthoritativeLookup\nset_option maxHeartbeats 40000000\nset_option maxRecDepth 24000\n'+s[b:]
(d/'TreeFastRoot.lean').write_text(root)
print([(f.name,f.stat().st_size) for f in d.glob('*.lean')])
