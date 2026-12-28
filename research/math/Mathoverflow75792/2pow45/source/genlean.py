"""Generate n=45 checker using credited n=20..44 proof framework.
Only row data, finite cost ranges, and final target are changed.
"""
import json,re,math,collections,pathlib
p=pathlib.Path('intcomplexity');S=(p/'prior-work/n20-44.lean').read_text();rows=json.load(open(p/'rows45-dp.json'))
# Count actual blocked lookups (not cheap); order table by usage to accelerate List.any.
from g_target import cheap,upper
e=upper(89);freq=collections.Counter()
def q(n,k):
 if not cheap(e,n,k):freq[n]+=1
for r in rows:
 n,k=r['m'],r['k'];z=r['code'];ds=[1]
 for prime,j in reversed(r['fs']):ds=[prime**i*x for i in range(j+1) for x in ds]
 for i in range(1,4):q(n-i,k-i)
 for u in ds:
  v=n//u
  if 1<u<=v:
   a=z%100;z//=100;q(u,a);q(v,k-a-1)
rows.sort(key=lambda r:(-freq[r['m']],r['m']))
ps=sorted({a for r in rows for a,b in r['fs']});oldprime=S.index('set_option maxHeartbeats 4000000 in\ntheorem p2');body_start=S.index('/-\nA finite certificate');ps_start=S.index('def ps : List ℕ');prefix=S[:oldprime];body=S[body_start:ps_start]
# Exact changes to finite cost bounds; adjust all corresponding Fin ranges.
def adjust(st):
 st=re.sub(r'\b(85|86|87|88)\b',lambda m: str(int(m.group(1))+2),st)
 st=st.replace('namespace PowerTwoCertificate','namespace PowerTwo45Certificate').replace('end PowerTwoCertificate','end PowerTwo45Certificate')
 return st
prefix=adjust(prefix);body=adjust(body)
prefix=prefix.replace('import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1','import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1',1)
prefix=prefix.replace('-- Credit: @pankajarm\n-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H1','-- Credit: @yaosio; checker framework adapted with attribution from @pankajarm\n-- proof of n=20..44, building on @zxcipo753 / PR #282398.\n-- Step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H1')
pp=[]
for a in ps:
 if a==2:
  pp.append('theorem p2 : Nat.Prime 2 := Nat.prime_two\n');continue
 j=0
 while a>=(2+2**j)**2:j+=1
 pp.append(f'set_option maxHeartbeats 4000000 in\ntheorem p{a} : Nat.Prime {a} :=\n  trialPrime {a} {j} (by decide) (by decide) (by decide +kernel)\n')
primelist='def ps : List ℕ := ['+', '.join(map(str,ps))+']\n\nlemma primes_sound : ∀ p ∈ ps, Nat.Prime p := by\n  intro p hp\n  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp\n  rcases hp with '+' | '.join(['rfl']*len(ps))+'\n'+''.join(f'  · exact p{a}\n' for a in ps)
table='\ndef table : List Row := [\n'+',\n'.join('  ⟨'+str(r['m'])+','+str(r['k'])+',['+', '.join(f'({a}, {b})' for a,b in r['fs'])+'],'+str(r['code'])+'⟩' for r in rows)+']\n'
end='''
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 24000 in
lemma table_checked : table.all (checkRow ps table) = true := by
  decide +kernel

lemma covered : table.any (fun r => r.m == 2^45 && decide (89 ≤ r.k)) = true := by
  decide +kernel

end PowerTwo45Certificate

open PowerTwo45Certificate Mathoverflow75792
theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn hn' he k hk hr
  subst n
  obtain ⟨r,hm,h'⟩ := List.any_eq_true.mp covered
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h'
  have hh : ¬ Reachable r.m r.k := rows_sound primes_sound table_checked (r.m+1) r hm (by omega)
  rw [h'.1] at hh
  exact hh (hr.le (by omega))
#print axioms OMA.solution
'''
(p/'lean/Solution.lean').write_text(prefix+'\n'.join(pp)+body+primelist+table+end)
# Local exact predicate/lemmas copied from pinned source and the actual parent reduction.
FC=pathlib.Path('toolchain/formal-conjectures/FormalConjectures/Mathoverflow/75792.lean').read_text();fc=FC[FC.index('inductive Reachable'):FC.index('/-- Auxiliary decision procedure')];fc=re.sub(r'@\[category test, AMS 11\]\n','',fc)
P=(p/'prior-work/parent.lean').read_text();parent=P[P.index('lemma E_mul'):P.index('lemma G_step_mul')]
header='import Mathlib.Tactic\nimport Mathlib.Data.Nat.Factorization.Basic\nimport Mathlib.Data.Nat.Prime.Int\nimport Mathlib.Data.Nat.Sqrt\n\nnamespace Mathoverflow75792\n'+fc+'\nend Mathoverflow75792\nnamespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1\nopen Mathoverflow75792\n'+parent+'\nend OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1\nnamespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\nopen Mathoverflow75792\ndef H1 : Prop := ∀ n : ℕ, 45 ≤ n → n ≤ 126 → n = 45 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k\nend OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1\n'
ss=(p/'lean/Solution.lean').read_text();(p/'lean/LocalCheck.lean').write_text(header+'\n'+ss[ss.index('\n')+1:]);print('rows',len(rows),'primes',len(ps),'solution bytes',len(ss),'default bounds')
