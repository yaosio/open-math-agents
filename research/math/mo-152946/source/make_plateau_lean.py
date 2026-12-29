import json,pathlib
d=json.load(open('../certificates/plateau-activation.json'))
states=[{int(p):e for p,e in s.items()} for s in d['states'][:3]]
def fac(n):
    a={};p=2
    while p*p<=n:
        if n%p==0:
            v=0
            while n%p==0:v+=1;n//=p
            a[p]=v
        p+=1 if p==2 else 2
    if n>1:a[n]=1
    return a
def prod(xs):return ' * '.join(f'({p} ^ {e})' for p,e in xs) or '1'
def singles(xs):return ' + '.join(f'Finsupp.single {p} {e}' for p,e in xs) or '0'
def finset(ps):return '{'+', '.join(map(str,ps))+'}'
allpr=sorted(set().union(*(set(s) for s in states),*(set(fac(e)) for s in states for e in s.values())))
lines=['import Mathlib.Data.Nat.Factorization.Basic','import Mathlib.Tactic.NormNum','import Mathlib.Tactic.NormNum.Prime','import Mathlib.Tactic.Positivity','open Finset','namespace PlateauActivation','noncomputable section','set_option linter.unusedSimpArgs false','def f (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, n.factorization p * p ^ (n.factorization p - 1)','',
"""private theorem f_nz (n : ℕ) : f n ≠ 0 := by
  unfold f
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact Nat.mul_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by simpa using hp))
    (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
private theorem f_fac (n : ℕ) :
    (f n).factorization = ∑ p ∈ n.primeFactors,
      ((n.factorization p).factorization + Finsupp.single p (n.factorization p - 1)) := by
  unfold f
  rw [Nat.factorization_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hn : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_mul hn (pow_ne_zero _ hpr.ne_zero), hpr.factorization_pow]
  · intro p hp
    exact Nat.mul_ne_zero (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by simpa using hp))
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
"""]
for p in allpr:lines.append(f'private lemma pr{p} : Nat.Prime {p} := by norm_num')
for i,s in enumerate(states):
    xs=list(s.items());lines += [
      f'def g{i} : ℕ →₀ ℕ := {singles(xs)}',
      f'private theorem g{i}_sup : g{i}.support = ({finset(s)} : Finset ℕ) := by',
      '  ext p; simp only [Finsupp.mem_support_iff, '+f'g{i}'+', Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]',
    ]
    for p in s:lines += [f'  by_cases h{p} : p = {p}',f'  · simp [h{p}]']
    lines += ['  simp ['+', '.join(f'h{p}, Ne.symm h{p}' for p in s)+']',
      f'private theorem g{i}_prime : ∀ p ∈ g{i}.support, Nat.Prime p := by',
      f'  rw [g{i}_sup]; intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp',
      '  rcases hp with '+' | '.join(['rfl']*len(s)),
      '  all_goals norm_num',
      f'def x{i} : ℕ := g{i}.prod (· ^ ·)',
      f'private theorem x{i}_nz : x{i} ≠ 0 := by',
      f'  apply Finsupp.prod_ne_zero_iff.mpr; intro p hp; exact pow_ne_zero _ (g{i}_prime p hp).ne_zero',
      f'private theorem x{i}_fac : x{i}.factorization = g{i} := Nat.prod_pow_factorization_eq_self g{i}_prime',
      f'private theorem x{i}_pf : x{i}.primeFactors = ({finset(s)} : Finset ℕ) := by',
      f'  rw [← Nat.support_factorization, x{i}_fac, g{i}_sup]']
for a in sorted(set(e for s in states for e in s.values())):
    z=fac(a)
    if a==1:lines += ['private theorem fac1 : (1:ℕ).factorization = 0 := by simp'];continue
    if len(z)==1 and a in z:
        lines += [f'private theorem fac{a} : ({a}:ℕ).factorization = {singles(z.items())} := pr{a}.factorization'];continue
    lines += [f'private theorem fac{a} : ({a}:ℕ).factorization = {singles(z.items())} := by',f'  have he : ({a}:ℕ) = {prod(z.items())} := by decide',f'  rw [he, '+', '.join(['Nat.factorization_mul (by positivity) (by positivity)']*(len(z)-1)+[f'pr{p}.factorization_pow' for p in z])+']']
for i,s in enumerate(states):
    y=min(i+1,2)
    lines += [f'theorem fx{i} : f x{i} = x{y} := by',
              f'  apply Nat.factorization_inj (f_nz _) x{y}_nz',
              f'  rw [f_fac, x{i}_pf, x{i}_fac'+(f', x{y}_fac]' if i!=y else ']'),
              f'  simp [g{i}, g{y}, Finset.sum_insert, Finset.sum_singleton, Finsupp.add_apply, Finsupp.single_apply, '+', '.join(f'fac{e}' for e in sorted(set(s.values())))+']',
              '  ext p',
              '  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply]']
    for p in allpr:lines.append(f'  by_cases h{p} : p = {p}\n  · simp [h{p}]')
    lines.append('  try simp ['+', '.join(f'h{p}, Ne.symm h{p}' for p in allpr)+']')
lines+=['theorem newPermanent : x0.factorization 3 = 0 ∧ (f x0).factorization 3 = 3 ∧ f (f (f x0)) = f (f x0) := by','  rw [fx0, fx1, fx2, x0_fac, x1_fac]','  simp [g0, g1, Finsupp.add_apply, Finsupp.single_apply]', 'theorem evenPlateau : x0.factorization 2 = 0 ∧ x1.factorization 2 = 0 ∧ x2.factorization 2 = 0 ∧ x2.factorization 3 = 3 := by', '  rw [x0_fac, x1_fac, x2_fac]', '  simp [g0, g1, g2, Finsupp.add_apply, Finsupp.single_apply]', 'end', 'end PlateauActivation','#print axioms PlateauActivation.newPermanent','#print axioms PlateauActivation.evenPlateau']
pathlib.Path('PlateauActivation.lean').write_text('\n'.join(lines)+'\n')
