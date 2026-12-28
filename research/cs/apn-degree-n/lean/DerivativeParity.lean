import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators
namespace APNDegreeParity

/-- Each value in the image of an APN derivative has exactly two inputs.
The following abstract finite-involution lemma sums one value from each pair. -/
theorem sum_image_pairs {X A : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid A] [DecidableEq A]
    (F : X → A) (p : X → X) (hp : Function.Involutive p)
    (hne : ∀ x, p x ≠ x)
    (hcard : ∀ b, (Finset.univ.filter fun x => F x + F (p x) = b).card ≤ 2) :
    (∑ b ∈ Finset.univ.image (fun x => F x + F (p x)), b) = ∑ x, F x := by
  classical
  let D := fun x => F x + F (p x)
  have hmaps : ∀ x ∈ (Finset.univ : Finset X), D x ∈ Finset.univ.image D :=
    fun x hx => Finset.mem_image_of_mem D hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
  have hpx : D (p x) = b := by
    dsimp [D] at hxb ⊢
    rw [hp x, add_comm]
    exact hxb
  have hset : ({x, p x} : Finset X) = Finset.univ.filter (fun y => D y = b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
      · simp [hpx]
    · have htwo : ({x, p x} : Finset X).card = 2 := by simp [Ne.symm (hne x)]
      rw [htwo]
      exact hcard b
  rw [← hset, Finset.sum_insert (by simp [Ne.symm (hne x)]), Finset.sum_singleton]
  exact hxb.symm

/-- The cardinality of the derivative image is half of the domain. -/
theorem card_image_pairs {X A : Type*} [Fintype X] [DecidableEq X]
    [AddCommMonoid A] [DecidableEq A]
    (F : X → A) (p : X → X) (hp : Function.Involutive p)
    (hne : ∀ x, p x ≠ x)
    (hcard : ∀ b, (Finset.univ.filter fun x => F x + F (p x) = b).card ≤ 2) :
    2 * (Finset.univ.image fun x => F x + F (p x)).card = Fintype.card X := by
  classical
  let D := fun x => F x + F (p x)
  have hmaps : ∀ x ∈ (Finset.univ : Finset X), D x ∈ Finset.univ.image D :=
    fun x hx => Finset.mem_image_of_mem D hx
  have htotal := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ b ∈ Finset.univ.image D, (Finset.univ.filter fun x => D x = b).card = 2 := by
    intro b hb
    obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp hb
    have hpx : D (p x) = b := by
      dsimp [D] at hxb ⊢
      rw [hp x, add_comm]
      exact hxb
    have hset : ({x, p x} : Finset X) = Finset.univ.filter (fun y => D y = b) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb⟩
        · simp [hpx]
      · simpa [Ne.symm (hne x)] using hcard b
    rw [← hset]
    simp [Ne.symm (hne x)]
  have heq : (∑ b ∈ Finset.univ.image D, (Finset.univ.filter fun x => D x = b).card) =
      ∑ _b ∈ Finset.univ.image D, 2 := Finset.sum_congr rfl hfib
  rw [heq] at htotal
  simpa [Nat.mul_comm] using htotal.symm

abbrev V (n : ℕ) := Fin n → ZMod 2

lemma add_self_zero {n : ℕ} (x : V n) : x+x=0 := by
  funext i
  change x i + x i = 0
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

/-- A finite set in a binary vector space invariant under a nonzero
translation has zero XOR if its size is a multiple of four. -/
theorem periodic_sum_zero {n : ℕ} (S : Finset (V n)) (d : V n) (hd : d ≠ 0)
    (hperiod : ∀ y ∈ S, y+d ∈ S) (hsize : 4 ∣ S.card) : ∑ y ∈ S, y = 0 := by
  classical
  have hex : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (funext h)
  obtain ⟨i, hi⟩ := hex
  let T := S.filter (fun y => y i = 0)
  let U := S.filter (fun y => y i ≠ 0)
  have hdi : d i = 1 := by
    have hh := ZMod.val_lt (d i)
    have h1 : (d i).val = 1 := by
      by_contra hbad
      have hz : (d i).val = 0 := by omega
      exact hi ((ZMod.val_eq_zero _).mp hz)
    exact (ZMod.val_injective 2) (by rw [h1]; decide)
  have hTU : ∀ x ∈ T, x+d ∈ U := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hperiod x h.1, ?_⟩
    change x i + d i ≠ 0
    rw [h.2,hdi,zero_add]
    decide
  have hUT : ∀ x ∈ U, x+d ∈ T := by
    intro x hx
    have h := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hperiod x h.1, ?_⟩
    change x i + d i = 0
    have hx1 : x i = 1 := by
      have hh := ZMod.val_lt (x i)
      have h1 : (x i).val = 1 := by
        by_contra hbad
        have hz : (x i).val = 0 := by omega
        exact h.2 ((ZMod.val_eq_zero _).mp hz)
      exact (ZMod.val_injective 2) (by rw [h1]; decide)
    rw [hx1,hdi]
    decide
  have hinv : ∀ x : V n, x+d+d=x := by intro x; rw [add_assoc,add_self_zero,add_zero]
  have hc : T.card = U.card := Finset.card_bij' (fun x _ => x+d) (fun x _ => x+d) hTU hUT
      (fun x _ => hinv x) (fun x _ => hinv x)
  have hs : ∑ y ∈ U, y = ∑ x ∈ T, (x+d) := by
    symm
    exact Finset.sum_bij' (fun x _ => x+d) (fun x _ => x+d) hTU hUT
      (fun x _ => hinv x) (fun x _ => hinv x) (fun _ _ => rfl)
  have htotal := Finset.card_filter_add_card_filter_not (s:=S) (fun y : V n => y i = 0)
  change T.card + U.card = S.card at htotal
  have heven : 2 ∣ T.card := by
    obtain ⟨k,hk⟩ := hsize
    exact ⟨k, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun y : V n => y i = 0) (fun y => y)]
  change (∑ y ∈ T, y) + (∑ y ∈ U, y)=0
  rw [hs, Finset.sum_add_distrib, Finset.sum_const, ← add_assoc, add_self_zero, zero_add]
  obtain ⟨k,hk⟩ := heven
  rw [hk, mul_nsmul, two_nsmul, add_self_zero, nsmul_zero]

/-- The global APN obstruction specializes the abstract pair-sum and period lemmas. -/
theorem apn_periodic_derivative {n : ℕ} (hn : 3 ≤ n)
    (F : V n → V n) (a d : V n) (ha : a ≠ 0) (hd : d ≠ 0)
    (hAPN : ∀ b, (Finset.univ.filter fun x => F x + F (x+a) = b).card ≤ 2)
    (hperiod : ∀ y ∈ Finset.univ.image (fun x => F x + F (x+a)),
       y+d ∈ Finset.univ.image (fun x => F x + F (x+a))) :
    ∑ x, F x = 0 := by
  classical
  let p : V n → V n := fun x => x+a
  let S : Finset (V n) := Finset.univ.image (fun x => F x + F (p x))
  have hp : Function.Involutive p := by
    intro x
    dsimp [p]
    rw [add_assoc,add_self_zero,add_zero]
  have hne : ∀ x, p x ≠ x := by
    intro x hx
    apply ha
    exact add_left_cancel (show x+a=x+0 by simpa [p] using hx)
  have hsum := sum_image_pairs F p hp hne hAPN
  have hcard := card_image_pairs F p hp hne hAPN
  change 2 * S.card = Fintype.card (V n) at hcard
  have hq : Fintype.card (V n) = 2^n := by
    simp [V, Fintype.card_fun, ZMod.card]
  have hpow : 2^n = 8 * 2^(n-3) := by
    have h : n = 3+(n-3) := by omega
    conv_lhs => rw [h,pow_add]
    rfl
  have hsize : 4 ∣ S.card := by
    rw [hq,hpow] at hcard
    exact ⟨2^(n-3), by omega⟩
  exact hsum.symm.trans (periodic_sum_zero S d hd hperiod hsize)

#print axioms sum_image_pairs
#print axioms card_image_pairs
#print axioms periodic_sum_zero
#print axioms apn_periodic_derivative
end APNDegreeParity
