import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace IntStretch
open Finset

set_option maxHeartbeats 1000000 in
/-- Exact extension from finite stretched integer anchor values. The target
gaps are at least the original gaps. The map is strictly increasing on all
integers, not merely on the finite set of drawing coordinates. -/
theorem extend (A : Finset Int) (target : Int → Int)
    (h : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → target a - a ≤ target b - b) :
    ∃ f : Int → Int, StrictMono f ∧ ∀ a ∈ A, f a = target a := by
  classical
  by_cases ne : A.Nonempty
  · let delta := fun a => target a - a
    let d := (A.image delta).min' (ne.image delta)
    let offsets (x : Int) := insert d ((A.filter (fun a => a ≤ x)).image delta)
    have nonempty (x : Int) : (offsets x).Nonempty := ⟨d,mem_insert_self _ _⟩
    let g := fun x => (offsets x).max' (nonempty x)
    have mono : Monotone g := by
      intro a b le
      apply max'_le
      intro t ht
      apply le_max'
      rcases mem_insert.mp ht with eq|m
      · exact mem_insert.mpr (Or.inl eq)
      · obtain ⟨c,hc,rfl⟩ := mem_image.mp m
        exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨c,mem_filter.mpr
          ⟨(mem_filter.mp hc).1,(mem_filter.mp hc).2.trans le⟩,rfl⟩))
    have at_anchor (a : Int) (ha : a ∈ A) : g a = delta a := by
      apply le_antisymm
      · apply max'_le
        intro t ht
        rcases mem_insert.mp ht with eq|m
        · rw [eq]
          exact min'_le _ _ (mem_image.mpr ⟨a,ha,rfl⟩)
        · obtain ⟨c,hc,rfl⟩ := mem_image.mp m
          exact h c (mem_filter.mp hc).1 a ha (mem_filter.mp hc).2
      · have m : delta a ∈ offsets a := mem_insert.mpr (Or.inr
          (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,le_rfl⟩,rfl⟩))
        exact le_max' (offsets a) (delta a) m
    refine ⟨fun x => x+g x,?_ ,?_⟩
    · intro a b ab
      exact add_lt_add_of_lt_of_le ab (mono ab.le)
    · intro a ha
      change a + g a = target a
      rw [at_anchor a ha]
      change a + (target a-a) = target a
      omega
  · exact ⟨id,strictMono_id,fun a ha => (ne ⟨a,ha⟩).elim⟩

#print axioms extend
end IntStretch
