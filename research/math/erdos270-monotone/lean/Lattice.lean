import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

open Finset
namespace Erdos270Lattice

/-- Sharper Kummer bound: the carries and the initial trailing zeros of the chosen
index occupy disjoint places. Hence k times choose n k divides lcm(1..n). -/
theorem mul_choose_dvd_lcmUpto {n k : ℕ} (hk : k ≠ 0) (hkn : k ≤ n) :
    k * n.choose k ∣ Nat.lcmUpto n := by
  have hc : n.choose k ≠ 0 := Nat.choose_ne_zero hkn
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.mul_ne_zero hk hc)
    (Nat.lcmUpto_ne_zero n)]
  intro p hp
  rw [Nat.factorization_mul hk hc, Finsupp.add_apply, Nat.factorization_lcmUpto n hp]
  let b := (p.log n).succ
  have hdisj : Disjoint
      {i ∈ Ico 1 b | p ^ i ∣ k}
      {i ∈ Ico 1 b | p ^ i ≤ k % p ^ i + (n-k) % p ^ i} := by
    simp +contextual [Finset.disjoint_left, Nat.dvd_iff_mod_eq_zero, Nat.mod_lt _ (pow_pos hp.pos _)]
  have hb : n < p^b := Nat.lt_pow_succ_log_self hp.one_lt n
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (Nat.pos_of_ne_zero hk) (hkn.trans_lt hb),
      Nat.factorization_choose hp hkn (by exact Nat.lt_succ_self _),
      ← card_union_of_disjoint hdisj, filter_union_right]
  have hh := (Ico 1 b).card_filter_le
    (fun i => p ^ i ∣ k ∨ p ^ i ≤ k % p ^ i + (n-k) % p ^ i)
  simpa [b, Nat.card_Ico] using hh

/-- Every length-h consecutive product ending by n+h divides (h−1)! lcm(1..n+h). -/
theorem block_dvd {n i h : ℕ} (hi : i ≤ n) (hh : 0 < h) :
    (i+1).ascFactorial h ∣ (h-1).factorial * Nat.lcmUpto (n+h) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  have hf : h.factorial = h*(h-1).factorial := by
    have he : h=(h-1)+1 := by omega
    conv_lhs => rw [he,Nat.factorial_succ]
    rw [← he]
  rw [hf, Nat.mul_comm h (h-1).factorial, Nat.mul_assoc]
  apply Nat.mul_dvd_mul_left
  have hd := mul_choose_dvd_lcmUpto (n:=i+h) (k:=h) (Nat.ne_of_gt hh) (by omega)
  refine hd.trans ?_
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro x hx
  exact Finset.dvd_lcm (by
    simp only [Finset.mem_Icc] at hx ⊢
    omega)

/-- Vertical binomial lcm identity. The upper bound uses Kummer, and the
lower bound is from an explicit divisible binomial coefficient for every prime power. -/
theorem lcm_mul_choose_eq {n h : ℕ} (hh : 0 < h) (hhn : h ≤ n) :
    (Finset.range (n+1)).lcm (fun i => h * (i+h).choose h) = Nat.lcmUpto (n+h) := by
  let L := (Finset.range (n+1)).lcm (fun i => h * (i+h).choose h)
  change L = Nat.lcmUpto (n+h)
  have hL : L ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi
    exact Nat.mul_ne_zero hh.ne' (Nat.choose_ne_zero (by omega))
  apply Nat.dvd_antisymm
  · unfold L
    apply Finset.lcm_dvd
    intro i hi
    have hi' : i ≤ n := by simpa using hi
    exact (mul_choose_dvd_lcmUpto (n:=i+h) (k:=h) hh.ne' (by omega)).trans (by
      unfold Nat.lcmUpto
      apply Finset.lcm_dvd
      intro x hx
      exact Finset.dvd_lcm (by simp only [Finset.mem_Icc] at hx ⊢; omega))
  · rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) hL]
    intro p hp
    rw [Nat.factorization_lcmUpto _ hp]
    let e := p.log (n+h)
    let r := p^e
    have hr0 : 0 < r := pow_pos hp.pos _
    have hr : r ≤ n+h := Nat.pow_log_le_self p (by omega)
    have hdvd : r ∣ L := by
      by_cases hhr : h ≤ r
      · let i := r-h
        have hi : i ≤ n := by dsimp [i]; omega
        have he : i+h=r := by dsimp [i]; omega
        have hd : r ∣ h*(i+h).choose h := by
          rw [he]
          have h1 : r-1+1=r := by omega
          have h2 : h-1+1=h := by omega
          have heq := Nat.add_one_mul_choose_eq (r-1) (h-1)
          rw [h1,h2,Nat.mul_comm (r.choose h) h] at heq
          rw [← heq]
          exact dvd_mul_right _ _
        exact hd.trans (Finset.dvd_lcm (f:=fun i => h*(i+h).choose h)
          (Finset.mem_range.mpr (by omega : i<n+1)))
      · let i := r-1
        have hi : i ≤ n := by dsimp [i]; omega
        have hd : r ∣ h*(i+h).choose h := by
          have h2 : h-1+1=h := by omega
          have heq := Nat.choose_succ_right_eq (i+h) (h-1)
          rw [h2,Nat.mul_comm ((i+h).choose h) h] at heq
          have he : i+h-(h-1)=r := by dsimp [i]; omega
          rw [he] at heq
          rw [heq]
          exact dvd_mul_left _ _
        exact hd.trans (Finset.dvd_lcm (f:=fun i => h*(i+h).choose h)
          (Finset.mem_range.mpr (by omega : i<n+1)))
    have hv := Nat.factorization_le_factorization_of_dvd_right (a:=p) hdvd hr0.ne' hL
    change (p^e).factorization p ≤ L.factorization p at hv
    simpa [Nat.factorization_pow_self hp,hp.factorization_self,e] using hv

#print axioms mul_choose_dvd_lcmUpto
#print axioms block_dvd
#print axioms lcm_mul_choose_eq
end Erdos270Lattice
