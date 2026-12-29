"""Generate Lean-checkable binary interval coverage certificates (logic only)."""
from pathlib import Path
import json

def lit(l):return f'({l[0]}, '+('true' if l[1] else 'false')+')'
def clause(c):return '['+', '.join(map(lit,c))+']'
def cert(t,C):
 if t[0]=='leaf':return '(.leaf '+clause(C[t[1]])+')'
 return f'(.branch {t[1]} {cert(t[2][0],C)} {cert(t[2][1],C)})'
print('import IntervalCover\nnamespace IntervalCoverCertificates\nopen IntervalCover\nset_option maxRecDepth 2000')
for atom in ['k4','cube','dodecahedron']:
 r=json.load(open('prism-hamilton/notes/'+atom+'-intervals-compact.json'));assert len(r['cert'])==9
 for i,x in enumerate(r['cert']):
  C=x['clauses'];name=atom+'_'+str(i)
  print(f'def {name}_C : List Clause := ['+', '.join(map(clause,C))+']')
  print(f'def {name}_t : Cert := {cert(x["unsat_tree"],C)}')
  print(f'theorem {name} : ∀ a : Nat → Bool, ∃ c ∈ {name}_C, ∀ l ∈ c, a l.1 ≠ l.2 :=\n  covers {name}_C {name}_t (by decide)')
 print('#print axioms '+atom+'_8')
print('end IntervalCoverCertificates')
