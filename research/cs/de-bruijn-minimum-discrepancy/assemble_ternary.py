"""Assemble standalone H3 with only pinned Mathlib dependencies."""
from pathlib import Path
import re
mods=['N2Block','SmallWords','BinaryJoin','BinaryGreedy','TernaryRegister','TernaryGreedy','TernaryFinal','TernaryDelta','TernaryCoreIndex','TernaryCoreStep','TernaryCoreEval','TernaryCoreRank','TernaryCoreValid','TernaryCore','TernaryBoundary','TernaryBoundaryAlgebra','TernaryBoundaryExclusion','TernaryBoundaryDirect','TernaryBoundaryTable','TernarySmall','TernaryComplete']
imports=[]
for m in mods:
 for l in Path(m+'.lean').read_text().splitlines():
  if l.startswith('import ') and l[7:] not in mods and l not in imports:imports.append(l)
out=imports+['set_option linter.unusedSimpArgs false','set_option linter.unnecessarySeqFocus false','set_option linter.unusedTactic false']
for m in mods:
 out+=['\n/-! Module '+m+' -/\n']+[l for l in Path(m+'.lean').read_text().splitlines() if not l.startswith('import ') and not l.startswith('#print axioms')]
out+=['\n#print axioms TernaryComplete.H3\n']
text='\n'.join(out)
text=text.replace('→',' → ').replace('≤',' ≤ ').replace('%',' % ')
text=re.sub(r'<(?![;=])',' < ',text)
Path('TernaryCombined.lean').write_text(text)
print('bytes',len(text.encode()))
