import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace CompositePrimitiveSupply
open Finset Polynomial
open scoped BigOperators Nat
set_option linter.style.haveILetI false
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/oeis-a193072.R2.H2.R1.lean#L42-L58 (via LTS Wiki)
theorem prime_dvd_geometric_sum_of_exact_order {p d k q : ℕ}
    (hd : 1 < d) (hq : q.Prime) (ho : orderOf (p : ZMod q) = d) (hdk : d ∣ k) :
    q ∣ ∑ i ∈ range k, p^i := by
  let _ : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := p
  have hx : x ≠ 1 := by
    intro h
    have hh := orderOf_eq_one_iff.mpr h
    change orderOf x = d at ho
    omega
  have hpow : x^k = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ hdk)
  have hgeom := geom_sum_mul x k
  rw [hpow, sub_self] at hgeom
  have hz := (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hx)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact hz

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/oeis-a193072.R2.H2.R1.lean#L64-L79 (via LTS Wiki)
theorem order_of_cyclo_dvd {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = ordCompl[q] n := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let k := n.factorization q
  have hm : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hn
  let _ : NeZero (m : ZMod q) := ⟨fun h => hm ((ZMod.natCast_eq_zero_iff m q).mp h)⟩
  have hm' : q^k * m = n := Nat.ordProj_mul_ordCompl_eq_self n q
  have hroot : (cyclotomic n (ZMod q)).IsRoot (p : ZMod q) := by
    have hz : (q : ℤ) ∣ (cyclotomic n ℤ).eval ↑p := Int.natCast_dvd.mpr hd
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz
    rw [IsRoot.def]
    simpa using (cyclotomic.eval_apply (p : ℤ) n (Int.castRingHom (ZMod q))).trans hz'
  rw [← hm'] at hroot
  exact ((isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot).eq_orderOf.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/oeis-a193072.R2.H2.R1.lean#L81-L104 (via LTS Wiki)
theorem cyclo_dvd_prime_is_largest_or_exact {p n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hd : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) :
    orderOf (p : ZMod q) = n ∨ (q ∣ n ∧ ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q) := by
  have ho := order_of_cyclo_dvd hn hq hd
  by_cases hqn : q ∣ n
  · right
    refine ⟨hqn, ?_⟩
    let _ : Fact q.Prime := ⟨hq⟩
    have hxp : (p : ZMod q) ≠ 0 := by
      intro hx
      rw [hx, orderOf_zero] at ho
      exact (Nat.not_dvd_ordCompl hq hn) (ho ▸ dvd_zero q)
    have hmod := ZMod.orderOf_dvd_card_sub_one hxp
    rw [ho] at hmod
    intro r hr hrn
    have he := Nat.ordProj_mul_ordCompl_eq_self n q
    rw [← he] at hrn
    rcases hr.dvd_mul.mp hrn with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq |>.mp (hr.dvd_of_dvd_pow h)).le
    · have hq1 := hq.one_lt
      have hh := Nat.le_of_dvd (by omega : 0 < q-1) (h.trans hmod)
      omega
  · left
    exact ho.trans ((Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hq).mpr (Or.inr hqn))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/oeis-a193072.R2.H2.R1.lean#L106-L167 (via LTS Wiki)
theorem cyclo_factorization_le_one_of_dvd_index {p n q : ℕ} (hp : 1 < p)
    (hn : 1 < n) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hqC : q ∣ ((cyclotomic n ℤ).eval (p : ℤ)).natAbs) : (((cyclotomic n ℤ).eval (p : ℤ)).natAbs).factorization q ≤ 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let m := ordCompl[q] n
  let a := n.factorization q
  have ha : 0 < a := hq.factorization_pos_of_dvd hn.ne_zero hqn
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let d := q^j*m
  have hnd : n = d*q := by
    have hh := Nat.ordProj_mul_ordCompl_eq_self n q
    change q^a * m = n at hh
    rw [hj, pow_succ] at hh
    dsimp [d]
    nlinarith only [hh]
  have hd0 : d ≠ 0 := by
    intro hz
    simp [hnd, hz] at hn
  have hlt : d < n := by
    rw [hnd]
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.pos_of_ne_zero hd0)
  have hdivide : d ∣ n := ⟨q, hnd⟩
  have horder := order_of_cyclo_dvd hn.ne_zero hq hqC
  change orderOf (p : ZMod q) = m at horder
  have hqd : q ∣ p^d-1 := by
    have ho : orderOf (p : ZMod q) ∣ d := by
      rw [horder]
      exact dvd_mul_left _ _
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp ho
  have hqpd : ¬ q ∣ p^d := by
    intro hh
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hh
    have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
    rw [Nat.cast_sub (one_le_pow₀ hp.le), Nat.cast_one, hz, zero_sub, neg_eq_zero] at hz'
    exact one_ne_zero hz'
  have hval := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2)
    (one_lt_pow₀ hp hd0) hqd hqpd hq.ne_zero
  rw [one_pow, ← pow_mul, ← hnd, show padicValNat q q = 1 by simpa only [pow_one] using padicValNat.prime_pow (p := q) 1] at hval
  have hpoly := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
    (Nat.mem_properDivisors.mpr ⟨hdivide, hlt⟩)
  have heval := map_dvd (evalRingHom (p : ℤ)) hpoly
  change ((X^d-1)*cyclotomic n ℤ).eval (p : ℤ) ∣
    (X^n-1 : ℤ[X]).eval (p : ℤ) at heval
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at heval
  have hnat := Int.natAbs_dvd_natAbs.mpr heval
  have habs (i : ℕ) : ((p : ℤ)^i-1).natAbs = p^i-1 := by
    rw [← Int.natCast_pow, ← Int.natCast_one,
      ← Int.natCast_sub (one_le_pow₀ hp.le), Int.natAbs_natCast]
  rw [Int.natAbs_mul, habs, habs] at hnat
  change (p^d-1)*((cyclotomic n ℤ).eval (p : ℤ)).natAbs ∣ p^n-1 at hnat
  have hA := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hd0)).ne'
  have hB := (Nat.sub_pos_of_lt (one_lt_pow₀ hp hn.ne_zero)).ne'
  have hC : ((cyclotomic n ℤ).eval (p : ℤ)).natAbs ≠ 0 := by
    have hc := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp.ne'
    change (p-1)^n.totient < ((cyclotomic n ℤ).eval (p : ℤ)).natAbs at hc
    omega
  have hle := (Nat.factorization_le_iff_dvd (mul_ne_zero hA hC) hB).mpr hnat q
  rw [Nat.factorization_mul hA hC, Finsupp.add_apply, Nat.factorization_def _ hq,
    Nat.factorization_def (p^n-1) hq] at hle
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2501d4e4f59917f8066e1c09ccd292e555c2e777/reductions/oeis-a193072.R2.H2.R1.lean#L170-L216 (via LTS Wiki)
theorem exists_prime_of_exact_order {p n : ℕ} (hp : 3 ≤ p) (hn : 1 < n) (hOddPrime : ∃r:ℕ,r.Prime∧r≠2∧r∣n) :
    ∃ q : ℕ, q.Prime ∧ orderOf (p : ZMod q) = n := by
  let C := ((cyclotomic n ℤ).eval (p : ℤ)).natAbs
  have hp1 : 1 < p := by omega
  have hlow : (p-1)^n.totient < C := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn hp1.ne'
  have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
  have hc : 1 < C := by
    have hh := Nat.le_self_pow hpos.ne' (p-1)
    omega
  by_contra! hnone
  let q := C.minFac
  have hq : q.Prime := Nat.minFac_prime hc.ne'
  have hqd : q ∣ C := Nat.minFac_dvd _
  obtain ⟨hqn, hmax⟩ :=
    (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hq hqd).resolve_left (hnone q hq)
  have hq2:q≠2:=by
    obtain ⟨r,hr,hr2,hrD⟩:=hOddPrime
    intro he
    have hle:=hmax r hr hrD
    rw [he] at hle
    have h2:=hr.two_le
    omega
  have hval := cyclo_factorization_le_one_of_dvd_index hp1 hn hq hq2 hqn hqd
  change C.factorization q ≤ 1 at hval
  have hf : C.factorization = Finsupp.single q (C.factorization q) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i hne
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        obtain ⟨hrn, hmax'⟩ :=
          (cyclo_dvd_prime_is_largest_or_exact hn.ne_zero hr hd).resolve_left (hnone r hr)
        exact hne (le_antisymm (hmax' q hq hqn) (hmax r hr hrn))
      · exact Nat.factorization_eq_zero_of_not_prime _ hr
  have hCeq := Nat.eq_pow_of_factorization_eq_single hc.ne_zero hf
  have hcle : C ≤ q := by
    rw [hCeq]
    simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hval
  have htot := Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd hqn)
  rw [Nat.totient_prime hq] at htot
  have hlarge : q ≤ (p-1)^n.totient := by
    have htwo : 2 ≤ p-1 := by omega
    calc
      q ≤ 2^(q-1) := by
        have := (q-1).lt_two_pow_self
        omega
      _ ≤ 2^n.totient := Nat.pow_le_pow_right (by decide) htot
      _ ≤ (p-1)^n.totient := Nat.pow_le_pow_left htwo _
  omega


#print axioms exists_prime_of_exact_order
end CompositePrimitiveSupply
