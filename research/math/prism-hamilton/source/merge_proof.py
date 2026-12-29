from pathlib import Path
import sys
p=Path(__file__).resolve().parent
# Official parent imports all Mathlib; mirror version uses selected dependencies.
parent='OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1'
mods=['Glue','ThreeSwitch','ChooseAlt','LocalData','LocalCheck','Assemble','FactorCore','Interface','CycleHelpers','Root']
imports=set()
for m in mods:
 for l in (p/(m+'.lean')).read_text().splitlines():
  if l.startswith('import Mathlib.'):imports.add(l)
head='import StatementMirror\n'+'\n'.join(sorted(imports)) if 'mirror' in sys.argv else 'import '+parent
parts=[head,'\n/- Monochromatic square transfer. Structural proof and finite local certificates.\n  Credits: @justinehler for Part 1 Hamilton cycle/2-factor equivalence from merged reduction PR #376017;\n  Sadie and independent helper for generic path replacement and three-edge switch.\n  Research: https://github.com/yaosio/open-math-agents/tree/cs-open-research/research/math/prism-hamilton\n  Root notes #3319444, #3319563 and step plan #3319785. -/\n']
for m in mods:
 data=(p/(m+'.lean')).read_text().splitlines();data=[line for line in data if not line.startswith(('import ','#print ','#check ','#eval '))]
 parts.append('\n-- Module '+m+'\n'+'\n'.join(data))
out=p.parent/('MergedMirror.lean' if 'mirror' in sys.argv else 'H2Proof.lean');out.write_text('\n'.join(parts)+'\n')
print(out.name,out.stat().st_size)
