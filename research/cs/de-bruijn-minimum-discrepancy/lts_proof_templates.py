"""Generate exact candidate H1/H2 proof files once R1 is reviewed and merged.
The caller must verify actual declaration/module names from the merged skeleton;
never submit these placeholders before that step.
"""
from pathlib import Path
import re
H2 = Path('N2FinalCombined.lean').read_text()
H2 = re.sub(r'<(?![;=])',' < ',H2)
H2 = re.sub(r'\bsign_mul\b','Equiv.Perm.sign_mul',H2)
H1 = Path('BinaryCombined.lean').read_text()
for hx,body,thm in [('H1',H1,'BinaryFinal.H1'),('H2',H2,'N2Final.H2')]:
    body = '\n'.join(line for line in body.splitlines() if not line.startswith('import '))
    # This line is deliberately a placeholder until merged skeleton verified.
    output='import OMAReductions.R_de_bruijn_minimum_discrepancy_R1\n'+body
    output+=f'\n\ntheorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R1.{hx} := {thm}\n#print axioms OMA.solution\n'
    Path('de-bruijn-minimum-discrepancy.R1.'+hx+'.candidate.lean').write_text(output)
