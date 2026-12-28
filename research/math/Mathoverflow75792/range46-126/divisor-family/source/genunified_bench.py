"""Reproduce the ten identical sampled checks; exclude shared primality/conversion setup."""
from pathlib import Path
import sys
p=Path('intcomplexity/lean')
for mode in sys.argv[1:] or ['','Match','Tree']:
 s=(p/f'UnifiedConcrete{mode}Sample.lean').read_text()
 a=s.index('set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 24000 in\nlemma primeData_checked');b=s.index('def tr0',a);s=s[:a]+s[b:]
 a=s.index('lemma fwd :');b=s.index('def checkSparseBlock',a);s=s[:a]+s[b:]
 a=s.index('lemma sparseSample');s=s[:a]+'set_option profiler true\n'
 for j in [0,8,16,24,80,140]:s+=f'lemma sparseSample{j} : checkSparseBlock {j}=true := by decide +kernel\n#check sparseSample{j}\n'
 for j in [0,32,100,200]:s+=f'lemma familySample{j} : checkFamilyBlock {j}=true := by decide +kernel\n#check familySample{j}\n'
 s+='end UnifiedConcrete\n';(p/f'UnifiedBench{mode or "Array"}.lean').write_text(s)
