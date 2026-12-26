"""Concatenate the checked modules into one standalone conditional Lean file.
This is not an official LTS proof until the final hypothesis is discharged."""
from pathlib import Path
mods='''N2Block LatinProlong CycleSplice CyclicLatin N2Latins N2SecondTrans PathDouble PairedRows BuildAlternating CyclicOrder IsoCore LatinExist IndexedCycle SystemBridge CycleCut Augment RainbowCut ReverseSystem RainbowOrder CycleEndpoint OddExtension SeedsSystem ZigzagSystem MultipleFour Compatible N2Induction N2Assembly SmallWords N2Conditional'''.split()
out=['import Lean','\nset_option linter.unusedSimpArgs false\n']
for m in mods:
 p=Path(m+'.lean')
 lines=p.read_text().splitlines()
 out+=['\n/-! Module '+m+' -/\n']+[l for l in lines if not l.startswith('import ') and not l.startswith('#print axioms')]
out+=['\n#print axioms N2Conditional.orderTwo\n']
text='\n'.join(out)
assert 'sorry' not in '\n'.join(l for l in text.splitlines() if not l.lstrip().startswith(('--','/-','*')))
Path('N2Combined.lean').write_text(text)
print('Combined bytes',len(text.encode()),'modules',len(mods))
