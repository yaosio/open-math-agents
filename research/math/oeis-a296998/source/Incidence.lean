import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

open Finset

namespace GridIncidence

/-- Count good four-sets by double counting forbidden-triple/four-set incidences.
The additive form is valid also when incidence count exceeds the number of four-sets. -/
theorem count_good {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hB : ∀ T ∈ B, T.card = 3)
    (hcap : ∀ Q ∈ (univ : Finset V).powersetCard 4,
      (B.filter (· ⊆ Q)).card ≤ 2) :
    (((univ : Finset V).powersetCard 4).filter
      (fun Q => (B.filter (· ⊆ Q)).card = 0)).card +
      B.card * (Fintype.card V - 3) =
    (Fintype.card V).choose 4 +
      (((univ : Finset V).powersetCard 4).filter
        (fun Q => (B.filter (· ⊆ Q)).card = 2)).card := by
  classical
  let U := (univ : Finset V).powersetCard 4
  let c (Q : Finset V) := (B.filter (· ⊆ Q)).card
  have hcount : (∑ Q ∈ U, c Q) = B.card * (Fintype.card V - 3) := by
    have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := B) (t := U) (fun T Q : Finset V => T ⊆ Q)
    calc
      (∑ Q ∈ U, c Q) = ∑ T ∈ B, (U.filter (T ⊆ ·)).card := hd.symm
      _ = ∑ _T ∈ B, (Fintype.card V - 3) := by
        apply sum_congr rfl
        intro T ht
        dsimp [U]
        rw [card_filter_powersetCard_subset T univ 4 (subset_univ T)
          (by rw [hB T ht]; decide), hB T ht, card_univ]
        simp
      _ = _ := by simp
  have hsum : (U.filter (fun Q => c Q = 0)).card + (∑ Q ∈ U, c Q) =
      U.card + (U.filter (fun Q => c Q = 2)).card := by
    simp_rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro Q hQ
    have hc : c Q ≤ 2 := hcap Q hQ
    interval_cases h : c Q <;> simp [h]
  change (U.filter (fun Q => c Q = 0)).card + B.card * (Fintype.card V - 3) =
    (Fintype.card V).choose 4 + (U.filter (fun Q => c Q = 2)).card
  rw [← hcount, ← card_univ (α := V), ← card_powersetCard]
  exact hsum

#print axioms count_good
end GridIncidence
