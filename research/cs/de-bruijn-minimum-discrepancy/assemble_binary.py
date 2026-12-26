"""Standalone exact H1 binary de Bruijn proof."""
from pathlib import Path
import re
mods=['N2Block','BinaryJoin','BinaryGreedy','BinaryRegister','BinaryFinal']
imports=[]
for m in mods:
 for l in Path(m+'.lean').read_text().splitlines():
  if l.startswith('import ') and l[7:] not in mods and l not in imports: imports.append(l)
out=imports+['set_option linter.unusedSimpArgs false']
for m in mods:
 out+=['\n/-! Module '+m+' -/\n']+[l for l in Path(m+'.lean').read_text().splitlines() if not l.startswith('import ') and not l.startswith('#print axioms')]
out+=['\n#print axioms BinaryFinal.H1\n']
text='\n'.join(out)
# Avoid extra Mathlib notation such as →o, <m.
text=text.replace('→',' → ').replace('≤',' ≤ ').replace('%',' % ')
text=re.sub(r'<(?![;=])',' < ',text)
Path('BinaryCombined.lean').write_text(text)
print('bytes',len(text.encode()))
