import KeyWitness
namespace SelectionProjection.Certificate
open Finset

theorem maskSet_injOn (n : ℕ) :
    Set.InjOn (maskSet n) {m : ℕ | m < 2^n} := by
  intro a ha b hb hab
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · have he := congrArg (fun S : Finset (Fin n) => decide ((⟨i,h⟩ : Fin n) ∈ S)) hab
    simpa [maskSet] using he
  · have hpow : 2^n ≤ 2^i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

def lowerWeight {n : ℕ} (P : Matrix n) (L : Finset (Fin n)) : ℕ :=
  let b := (minB P Lᶜ).card-1
  2^b - (b+1)

def upperWeight {n : ℕ} (P : Matrix n) (A : Finset (Fin n)) : ℕ :=
  2^((maxB P A).card-1)

theorem phiB_sum {n : ℕ} (P : Matrix n) (hi : ∀ i, P i i = false)
    (ht : ∀ i j l, P i j = true → P j l = true → P i l = true) {k : ℕ} (hk : k < n) :
    phiB P k =
      ((∑ L ∈ downB P k, lowerWeight P L : ℕ) : ℤ) +
      ((∑ A ∈ downB P (k+1), upperWeight P A : ℕ) : ℤ) := by
  classical
  have hc := LB.card_C_eq_sum_b (spo P hi ht) (i:=k+1) (by omega)
    (by simpa using Nat.succ_le_of_lt hk)
  simp only [Nat.add_sub_cancel] at hc
  rw [←cb_eq P hi ht, ←downB_eq P hi ht] at hc
  simp only [LB.bOf, ←minB_eq P hi ht] at hc
  unfold phiB upperWeight lowerWeight
  rw [hc]
  push_cast
  have hh : ∀ L : Finset (Fin n),
      (↑(2 ^ ((minB P Lᶜ).card-1) - ((minB P Lᶜ).card-1+1)) : ℤ) =
      2^((minB P Lᶜ).card-1) - (↑((minB P Lᶜ).card-1) + 1) := by
    intro L
    rw [Nat.cast_sub (Nat.succ_le_of_lt Nat.lt_two_pow_self)]
    push_cast
    rfl
  push_cast
  simp only [hh]
  rw [Finset.sum_sub_distrib]
  omega

/-- A list of distinct, valid lower and upper ideals with enough total
weight proves the Phi bound. Omitted ideals only contribute nonnegative
weight. No enumeration of every subset is required. -/
def phiWitnessCheck {n : ℕ} (P : Matrix n) (k b : ℕ)
    (lower upper : Finset ℕ) : Bool :=
  decide ((∀ i, P i i = false) ∧
    (∀ i j l, P i j = true → P j l = true → P i l = true) ∧
    k < n ∧
    (∀ a ∈ lower, a < 2^n ∧ (maskSet n a).card = k ∧
      ∀ u v, P u v = true → v ∈ maskSet n a → u ∈ maskSet n a) ∧
    (∀ a ∈ upper, a < 2^n ∧ (maskSet n a).card = k+1 ∧
      ∀ u v, P u v = true → v ∈ maskSet n a → u ∈ maskSet n a) ∧
    2^b < (∑ a ∈ lower, lowerWeight P (maskSet n a)) +
          (∑ a ∈ upper, upperWeight P (maskSet n a)))

theorem phiWitnessCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    {lower upper : Finset ℕ} (h : phiWitnessCheck P k b lower upper = true) :
    Hard P k b := by
  obtain ⟨hi,ht,hk,hL,hU,hw⟩ := of_decide_eq_true h
  apply static_hard P hi ht hk
  left
  have hsubL : lower.image (maskSet n) ⊆ downB P k := by
    intro S hS
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨_,hc,hd⟩ := hL a ha
    simp only [downB,mem_filter,mem_univ,true_and]
    exact ⟨hc,hd⟩
  have hsubU : upper.image (maskSet n) ⊆ downB P (k+1) := by
    intro S hS
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hS
    obtain ⟨_,hc,hd⟩ := hU a ha
    simp only [downB,mem_filter,mem_univ,true_and]
    exact ⟨hc,hd⟩
  have hsumL := Finset.sum_le_sum_of_subset_of_nonneg (f:=lowerWeight P) hsubL
    (fun _ _ _ => Nat.zero_le _)
  have hsumU := Finset.sum_le_sum_of_subset_of_nonneg (f:=upperWeight P) hsubU
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (fun a ha c hc he => maskSet_injOn n (hL a ha).1 (hL c hc).1 he)] at hsumL
  rw [Finset.sum_image (fun a ha c hc he => maskSet_injOn n (hU a ha).1 (hU c hc).1 he)] at hsumU
  rw [←phiB_eq P hi ht, phiB_sum P hi ht hk]
  exact_mod_cast hw.trans_le (Nat.add_le_add hsumL hsumU)

#print axioms phiWitnessCheck_sound
end SelectionProjection.Certificate
