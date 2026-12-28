from pathlib import Path
import json,re,sys,collections
from range_shared import cheap
p=Path('intcomplexity');lo,hi=map(int,sys.argv[1:3]);K=2*hi-1;T=K//3+2;S=(p/'lean/Solution.lean').read_text();rows=json.load(open(p/f'rows-{lo}-{hi}.json'));E=__import__('frontier').upper(K)
# Optimize table ordering, as in the earlier checked certificate.
freq=collections.Counter()
def query(n,k):
 if not cheap(E,n,k):freq[n]+=1
for r in rows:
 for n,k in r['direct']:query(n,k)
rows.sort(key=lambda r:(-freq[r['m']],r['m']))
ps=sorted({a for r in rows for a,b in r['fs']});prefix=S[:S.index('theorem p2 : Nat.Prime 2')];body=S[S.index('/-\nA finite certificate'):S.index('lemma smallSummand')];tail=S[S.index('lemma rows_sound'):S.index('def ps : List ℕ')]
def adjust(s):
 s=re.sub(r'\b(87|88|89|90)\b',lambda m:str(int(m.group(1))+K-89),s)
 s=s.replace('PowerTwo45Certificate',f'PowerTwoRange{lo}to{hi}').replace('Fin 30',f'Fin {T}').replace('t < 30',f't < {T}').replace('3^30',f'3^{T}')
 return s
prefix=adjust(prefix);body=adjust(body);tail=adjust(tail)
prefix=prefix.replace('-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H1',f'-- New generalized certificate for exponents {lo}..{hi}.')
# Counts over complete valuation rather than a cap of 5; cheap_sound checks the exact factorization regardless.
a=body.index('def v (m : ℕ)');b=body.index('def cheap',a)
body=body[:a]+'''def strip3 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, m => if m % 3 = 0 then 1 + strip3 fuel (m/3) else 0

def v (m : ℕ) : ℕ := strip3 128 m

'''+body[b:]
body=body.replace('  fs : Factors\n  code : ℕ','  fs : Factors\n  c : ℕ\n  addCode : ℕ\n  code : ℕ').replace('z % 100','z % 1000').replace('z / 100','z / 1000').replace('Base-100 digits','Base-1000 digits')
lemmas=(p/'source/general_lemmas.txt').read_text().replace('MAXK',str(K)).replace('MAXFIN',str(K+1))
pp=[]
for a in ps:
 if a==2:pp.append('theorem p2 : Nat.Prime 2 := Nat.prime_two\n');continue
 j=0
 while a>=(2+2**j)**2:j+=1
 pp.append(f'set_option maxHeartbeats 4000000 in\ntheorem p{a} : Nat.Prime {a} :=\n  trialPrime {a} {j} (by decide) (by decide) (by decide +kernel)\n')
primelist='def ps : List ℕ := ['+', '.join(map(str,ps))+']\n\nlemma primes_sound : ∀ p ∈ ps, Nat.Prime p := by\n  intro p hp\n  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with '+' | '.join(['rfl']*len(ps))+'\n'+''.join(f'  · exact p{a}\n' for a in ps)
table='\ndef table : List Row := [\n'+',\n'.join('  ⟨'+str(r['m'])+','+str(r['k'])+',['+', '.join(f'({a}, {b})' for a,b in r['fs'])+'],'+str(r['c'])+','+str(r['addCode'])+','+str(r['code'])+'⟩' for r in rows)+']\n'
ns=f'PowerTwoRange{lo}to{hi}'
end=f'''
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma table_checked : table.all (checkRow ps table) = true := by
  decide +kernel

lemma covered : ∀ n : Fin {hi+1}, {lo} ≤ n.val →
    table.any (fun r => r.m == 2^n.val && decide (2*n.val ≤ r.k+1)) = true := by
  decide +kernel

theorem all_range : ∀ n, {lo} ≤ n → n ≤ {hi} → ∀ k < 2*n, ¬ Reachable (2^n) k := by
  intro n hn hn' k hk hr
  have h : table.any (fun r => r.m == 2^n && decide (2*n ≤ r.k+1)) = true :=
    covered ⟨n, by omega⟩ hn
  obtain ⟨r,hm,h'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_checked (r.m+1) r hm (by omega)
  rw [h'.1] at hh
  exact hh (hr.le (by omega))

#print axioms all_range
end {ns}
'''
ss=prefix+'\n'.join(pp)+body+lemmas+tail+primelist+table+end
(p/f'lean/Range{lo}to{hi}.lean').write_text(ss)
old=(p/'lean/LocalCheck.lean').read_text();head=old[:old.index('-- Credit: @yaosio; checker framework')];(p/f'lean/LocalRange{lo}to{hi}.lean').write_text(head+ss[ss.index('\n')+1:]);print('rows',len(rows),'primes',len(ps),'bytes',len(ss.encode()))
