"""Generate checked concrete mixed-radix comparisons from a minimized family."""
import json,sys
from pathlib import Path
sys.set_int_max_str_digits(0)
p=Path('intcomplexity')
d=json.loads((p/'family-min-m243b30-60-65.json').read_text())
f,weights,xs=d['factors'],d['weights'],d['residuals']
src=sum(x<<(3*i) for i,x in enumerate(xs))
F=sum(x<<(5*i) for i,x in enumerate(xs)); R=sum(x<<(5*i) for i,x in enumerate(xs[::-1]))
s=(p/'lean/FamilyWeighted.lean').read_text()
s+='''
namespace FamilyExample
open FamilyMask FamilyFactor FamilyGuard FamilyWord PackedBounds
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
s+=f'def source : ℕ := {src}\ndef forward : ℕ := {F}\ndef backward : ℕ := {R}\n'
s+=f'theorem testForward : convertWord 2 4 false 15 {len(xs)} source=forward := by decide +kernel\n'
s+=f'theorem testBackward : convertWord 2 4 true 15 {len(xs)} source=backward := by decide +kernel\n'
rows=[]
for idx,k in d['exact_indices']:
 a=[idx//stride%(e+1) for (pr,e),stride in zip(f,d['strides'])]
 t=k-1+2*d['offset']-sum(x*y for x,y in zip(a,weights))
 rows.append(f'({idx},{max(0,t)},['+','.join(f'({e+1},{v})' for (_,e),v in zip(f[::-1],a[::-1]))+'])')
s+='def shape : Box := ['+','.join(f'({e+1},{e})' for _,e in f[::-1])+']\n'
s+='def samples : List (ℕ × ℕ) := [' + ','.join(f'({idx},{k})' for idx,k in d['exact_indices'])+']\n'
s+='def weights : List ℕ := ['+','.join(map(str,weights[::-1]))+']\n'
s+='def wgt (exps : List ℕ) : ℕ := (List.zipWith (·*·) exps weights).sum\n'
s+='def check (row : ℕ × ℕ) : Bool := let exps := decode shape row.1; wordCheck 4 27648 forward backward row.1 (row.2-1+6-wgt exps) (mask 4 (List.zipWith (fun p a => (p.1,a)) shape exps))\n'
s+='theorem check10 : (samples.take 10).all check=true := by decide +kernel\n'
s+='theorem checkAll : samples.all check=true := by decide +kernel\n#print axioms checkAll\nend FamilyExample\n'
(p/'lean/FamilyExampleCompact.lean').write_text(s)
