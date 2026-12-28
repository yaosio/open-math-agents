"""Build a proof DAG of individually certified claims; no global table lookup/evaluation."""
from pathlib import Path
import json,sys,re
from range_shared import cheap
from frontier import upper
p=Path('intcomplexity');lo,hi=map(int,sys.argv[1:3]);K=2*hi-1;E=upper(K);s=(p/f'lean/IndexedRange{lo}to{hi}.lean').read_text();data=json.load(open(p/f'rows-{lo}-{hi}.json'));data.sort(key=lambda r:r['m']);idx={r['m']:i for i,r in enumerate(data)}
# No local index indirection. Reuse the exact structure of row soundness from the original checker.
s=s.replace('  dep : List ℕ\n','');a=s.index('def localRows');b=s.index('def checkRow',a);s=s[:a]+s[b:];s=s.replace('(localRows L r)','L').replace('(L : Array Row)','(L : List Row)').replace('{L : Array Row}','{L : List Row}').replace('(ihGlobal : Below L.toList r.m)','(ih : Below L r.m)');s=re.sub(r'  have ih : Below L r.m :=.*\n','',s)
a=s.index('lemma rows_sound');b=s.index('def pData',a);s=s[:a]+s[b:]
a=s.index('def table : Array');s=s[:a]
s+='''structure Cert where
  row : Row
  valid : ¬ Reachable row.m row.k

def makeCert (r : Row) (deps : List Cert)
    (h : checkRow ps (deps.map Cert.row) r = true) : Cert :=
  ⟨r, row_sound primes_sound r (by
    intro q hq _
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    exact c.valid) h⟩

'''
# Reference previously verified claims as the only non-cheap dependencies.
for i,r in enumerate(data):
 ds=sorted({idx[n] for n,k in r['direct'] if not cheap(E,n,k)});assert all(j<i for j in ds),(i,ds)
 s+=f'def c{i} : Cert := makeCert ⟨{r["m"]},{r["k"]},['+', '.join(f'({a},{b})' for a,b in r['fs'])+f'],{r["c"]},{r["addCode"]},{r["code"]}⟩ ['+', '.join(f'c{j}' for j in ds)+'] (by decide +kernel)\n'
s+=f'''\ntheorem all_range : ∀ n, {lo} ≤ n → n ≤ {hi} → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  intro n hn hn' k hk hr
  interval_cases n
'''
for n in range(lo,hi+1):
 i=idx[2**n];s+=f'  · have h : ¬ Reachable {2**n} {2*n-1} := c{i}.valid\n    exact h (hr.le (by omega))\n'
s+=f'\n#print axioms all_range\nend PowerTwoRange{lo}to{hi}\n'
s=s.replace('import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\n','import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors\n',1)
(p/f'lean/DirectRange{lo}to{hi}.lean').write_text(s);old=(p/'lean/LocalCheck.lean').read_text();head=old[:old.index('-- Credit: @yaosio; checker framework')].replace('import Mathlib.Tactic','import Mathlib.Tactic\nimport Mathlib.NumberTheory.LucasPrimality\nimport Mathlib.Data.Nat.Factors',1);(p/f'lean/LocalDirectRange{lo}to{hi}.lean').write_text(head+s[s.index('-- Credit:'):]);print('rows',len(data),'bytes',len(s.encode()))
