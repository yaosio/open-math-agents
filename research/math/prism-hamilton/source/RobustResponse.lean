import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

namespace RobustResponse
open Finset
variable {I P Q : Type} [Fintype P] [DecidableEq P]

noncomputable def good (R : Q → I → P → Prop) (q₀ : Q) (i : I) : Finset P := by
  classical
  exact Finset.univ.filter (fun p => ∃ q, q ≠ q₀ ∧ R q i p)

omit [DecidableEq P] in
theorem mem_good (R : Q → I → P → Prop) (q₀ : Q) (i : I) (p : P) :
    p ∈ good R q₀ i ↔ ∃ q, q ≠ q₀ ∧ R q i p := by
  classical
  simp [good]

/-- The robust response criterion for arbitrary finite choice alphabet P, arbitrary state set I,
    and any lower bound k on adversarially permitted choices at each state.
    To force an output different from q₀, some state must have more than |P|-k good choices. -/
theorem robust_iff (R : Q → I → P → Prop) (k : ℕ) :
    (∀ A : I → Finset P, (∀ i, k ≤ (A i).card) →
      ∀ q₀ : Q, ∃ q i p, q ≠ q₀ ∧ p ∈ A i ∧ R q i p) ↔
    ∀ q₀ : Q, ∃ i : I, Fintype.card P < k + (good R q₀ i).card := by
  classical
  constructor
  · intro h q₀
    by_contra hn
    push Not at hn
    let A : I → Finset P := fun i => Finset.univ \ good R q₀ i
    have hk : ∀ i, k ≤ (A i).card := by
      intro i
      have hcard := (good R q₀ i).card_sdiff_add_card_eq_card (Finset.subset_univ _)
      have hbound := hn i
      simp only [Finset.card_univ] at hcard
      change k ≤ (Finset.univ \ good R q₀ i).card
      omega
    obtain ⟨q,i,p,hneq,hp,hr⟩ := h A hk q₀
    have hp' : p ∉ good R q₀ i := (Finset.mem_sdiff.mp hp).2
    exact hp' ((mem_good R q₀ i p).mpr ⟨q,hneq,hr⟩)
  · intro h A hk q₀
    obtain ⟨i,hi⟩ := h q₀
    have hcard := Finset.card_union_add_card_inter (A i) (good R q₀ i)
    have huni := Finset.card_le_univ (A i ∪ good R q₀ i)
    have hki := hk i
    have hpos : 0 < (A i ∩ good R q₀ i).card := by omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨ha,hg⟩ := Finset.mem_inter.mp hp
    obtain ⟨q,hneq,hr⟩ := (mem_good R q₀ i p).mp hg
    exact ⟨q,i,p,hneq,ha,hr⟩

#print axioms robust_iff
end RobustResponse
