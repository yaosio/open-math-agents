import PeriodicAdjoin
import Mathlib.FieldTheory.Finite.Basic

namespace ChargePeriods
open Phase19 ChargeArithmetic RankCarry PeriodicAdjoin
open scoped BigOperators

theorem geom_modEq {x D : ℕ} (h : x ≡ 1 [MOD D]) (k : ℕ) :
    G x k ≡ k [MOD D] := by
  induction k with
  | zero => exact Nat.ModEq.refl 0
  | succ k ih =>
    rw [Gsucc]
    simpa using ih.add (h.pow k)

theorem geom_return {r D : ℕ} (h : r.Coprime D) :
    D∣G r (D.totient*D) := by
  have hr : r^D.totient ≡ 1 [MOD D] := Nat.ModEq.pow_totient h
  have hv : D∣G (r^D.totient) D := by
    apply Nat.dvd_of_mod_eq_zero
    have hm := geom_modEq hr D
    change G (r^D.totient) D % D = D % D at hm
    exact hm.trans (Nat.mod_self D)
  rw [G_times]
  exact dvd_mul_of_dvd_right hv _

theorem v_add_divisible {p F H : ℕ} (hp : p.Prime) (hF : 0<F)
    (hH : p^(v p F+1)∣H) : v p (F+H)=v p F := by
  have hSum : F+H≠0 := by omega
  have hLo : p^(v p F)∣F := (hp.pow_dvd_iff_le_factorization hF.ne').mpr le_rfl
  have hLoH : p^(v p F)∣H := (pow_dvd_pow p (Nat.le_succ _)).trans hH
  have hLower := (hp.pow_dvd_iff_le_factorization hSum).mp (dvd_add hLo hLoH)
  have hUpper : ¬v p F+1≤v p (F+H) := by
    intro ht
    have hTot := (hp.pow_dvd_iff_le_factorization hSum).mpr ht
    have hBad : p^(v p F+1)∣F := by simpa using Nat.dvd_sub hTot hH
    have hh := (hp.pow_dvd_iff_le_factorization hF.ne').mp hBad
    change v p F+1≤v p F at hh
    omega
  change v p F≤v p (F+H) at hLower
  omega

theorem row_preserved {r p A c : ℕ} (hp : p.Prime) (hA : 0<A)
    (h : p^(v p (G r A)+1) ∣ G r c) :
    v p (G r (A+c))=v p (G r A) := by
  rw [Gadd]
  exact v_add_divisible hp (Gpos _ _ hA) (dvd_mul_of_dvd_right h _)

theorem powprod_v {P : Finset ℕ} (hP : PrimeSet P) (a : ℕ → ℕ) (p : ℕ) :
    v p (PowProd P a) = if p∈P then a p else 0 := by
  classical
  unfold PowProd v
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hP r hr).ne_zero)]
  have hTerm : ∀ r∈P, (r^a r).factorization p = if r=p then a p else 0 := by
    intro r hr
    change v p (r^a r) = _
    rw [v_qpow (hP r hr)]
    by_cases he : r=p
    · simp [he]
    · simp [he,Ne.symm he]
  rw [Finset.sum_congr rfl hTerm]
  simp

def rowMod (Q : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∏ p ∈ Q.erase r, p^(v p (G r (a r+1))+1)

def rowPeriod (Q : Finset ℕ) (a : ℕ → ℕ) (r : ℕ) : ℕ :=
  (rowMod Q a r).totient * rowMod Q a r

theorem rowPeriod_pos {Q : Finset ℕ} (hQ : PrimeSet Q) (a : ℕ → ℕ) (r : ℕ) :
    0<rowPeriod Q a r := by
  unfold rowPeriod
  have hD : 0<rowMod Q a r := Finset.prod_pos (fun p hp =>
    pow_pos (hQ p (Finset.mem_of_mem_erase hp)).pos _)
  exact Nat.mul_pos (Nat.totient_pos.mpr hD) hD

theorem stable_sigma {P : Finset ℕ} (hP : PrimeSet P) {q : ℕ} (hq : q.Prime)
    (a c : ℕ → ℕ)
    (hC : ∀ r ∈ P, rowPeriod (insert q P) a r∣c r)
    {p : ℕ} (hp : p∈insert q P) :
    v p (sig (PowProd P (fun r => a r+c r))) = v p (sig (PowProd P a)) := by
  have hQ : PrimeSet (insert q P) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with h|h
    · exact h ▸ hq
    · exact hP _ h
  change (sig (PowProd P (fun r => a r+c r))).factorization p =
    (sig (PowProd P a)).factorization p
  rw [sigma_product hP,sigma_product hP,Nat.factorization_prod_apply (fun r hr => (Gpos _ _ (by omega)).ne'),
    Nat.factorization_prod_apply (fun r hr => (Gpos _ _ (by omega)).ne')]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases he : p=r
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hP r hr).one_lt (by omega)),
      Nat.factorization_eq_zero_of_not_dvd (own_not_dvd (hP r hr).one_lt (by omega))]
  · have hCopr : r.Coprime (rowMod (insert q P) a r) := by
      apply Nat.Coprime.prod_right
      intro s hs
      exact (((Nat.coprime_primes (hP r hr) (hQ s (Finset.mem_of_mem_erase hs))).mpr
        (Ne.symm (Finset.ne_of_mem_erase hs))).pow_right _)
    have hD : p^(v p (G r (a r+1))+1) ∣ rowMod (insert q P) a r :=
      Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨he,hp⟩)
    obtain ⟨k,hk⟩ := hC r hr
    have hd := period_funding (K:=k) (geom_return hCopr)
    rw [show a r+c r+1 = a r+1+c r by omega]
    exact row_preserved (hQ p hp) (by omega) (hD.trans (hk ▸ hd))

#print axioms stable_sigma
end ChargePeriods
