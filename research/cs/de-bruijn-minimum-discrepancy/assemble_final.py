"""Build one unconditional Lean file with Astra CyclePartner."""
from pathlib import Path
import re
mods='''N2Block LatinProlong CycleSplice CyclicLatin N2Latins N2SecondTrans PathDouble PairedRows BuildAlternating CyclicOrder IsoCore LatinExist IndexedCycle SystemBridge CycleCut Augment RainbowCut ReverseSystem RainbowOrder CycleEndpoint OddExtension SeedsSystem ZigzagSystem MultipleFour Compatible N2Induction N2Assembly SmallWords N2Conditional Reroot DoubleReroot SignBridge MixedSign ChooseEven FactorBridge AstraCyclePartner N2Final'''.split()
out=['import Lean','import Mathlib.GroupTheory.Perm.Cycle.Basic','import Mathlib.GroupTheory.Perm.Sign','import Mathlib.GroupTheory.Perm.Option','import Mathlib.GroupTheory.Perm.Fin','\nset_option linter.unusedSimpArgs false\n']
for m in mods:
 lines=Path(m+'.lean').read_text().splitlines()
 out+=['\n/-! Module '+m+' -/\n']+[l for l in lines if not l.startswith('import ') and not l.startswith('#print axioms')]
out+=['\n#print axioms N2Final.orderTwo\n#print axioms N2Final.H2\n']
text='\n'.join(out)
# Mathlib registers the token to; our core-only Iso field name is renamed.
text=re.sub(r'\bto\b','forward',text)
text=re.sub(r'\bUnique\b','UniquePred',text)
text=text.replace('%',' % ').replace('≤',' ≤ ').replace('→',' → ')
text=re.sub(r'(?<![.\w])symm\b','isoSymm',text)
text=text.replace('have hn:a.val≠0:=by simp [a]; omega\n            have hn1:a.val≠1:=by simp [a]; omega','have hn:a.val≠0:=by change (i.val+1)/2≠0; omega\n            have hn1:a.val≠1:=by change (i.val+1)/2≠1; omega')
Path('N2FinalCombined.lean').write_text(text)
print('Combined bytes',len(text.encode()),'modules',len(mods))
