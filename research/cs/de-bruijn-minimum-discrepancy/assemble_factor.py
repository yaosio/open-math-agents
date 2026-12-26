"""Build one Lean file; factorization hypothesis remains explicit."""
from pathlib import Path
import re
mods='''N2Block LatinProlong CycleSplice CyclicLatin N2Latins N2SecondTrans PathDouble PairedRows BuildAlternating CyclicOrder IsoCore LatinExist IndexedCycle SystemBridge CycleCut Augment RainbowCut ReverseSystem RainbowOrder CycleEndpoint OddExtension SeedsSystem ZigzagSystem MultipleFour Compatible N2Induction N2Assembly SmallWords N2Conditional Reroot DoubleReroot SignBridge MixedSign ChooseEven FactorBridge'''.split()
out=['import Lean','import Mathlib.GroupTheory.Perm.Cycle.Basic','import Mathlib.GroupTheory.Perm.Sign','import Mathlib.GroupTheory.Perm.Option','\nset_option linter.unusedSimpArgs false\n']
for m in mods:
 lines=Path(m+'.lean').read_text().splitlines()
 out+=['\n/-! Module '+m+' -/\n']+[l for l in lines if not l.startswith('import ') and not l.startswith('#print axioms')]
out+=['\nnamespace FactorBridge\n theorem orderTwo (factor:Factorization) : ∀ k, 2≤k → k≠3 → k≠4 → ∃ w:Nat→Fin k, N2Block.IsDeBruijn 2 k w ∧ ∀ s L (a b:Fin k), L≤k^2 → N2Block.occ w a s L ≤ N2Block.occ w b s L+2 := N2Conditional.orderTwo (remaining factor)\nend FactorBridge\n#print axioms FactorBridge.orderTwo']
text='\n'.join(out)
# Mathlib registers the token to; our core-only Iso field name is renamed.
text=re.sub(r'\bto\b','forward',text)
text=re.sub(r'\bUnique\b','UniquePred',text)
text=text.replace('%',' % ').replace('≤',' ≤ ').replace('→',' → ')
text=re.sub(r'(?<![.\w])symm\b','isoSymm',text)
text=text.replace('have hn:a.val≠0:=by simp [a]; omega\n            have hn1:a.val≠1:=by simp [a]; omega','have hn:a.val≠0:=by change (i.val+1)/2≠0; omega\n            have hn1:a.val≠1:=by change (i.val+1)/2≠1; omega')
Path('N2FactorCombined.lean').write_text(text)
print('Combined bytes',len(text.encode()),'modules',len(mods))
