import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

namespace CycleSigns
open Equiv Equiv.Perm Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Every permutation (including loops) admits alternating outgoing port
signs except for a same-sign transition at a cycle's smallest vertex.
A positive outgoing port uses true. The incoming port is its negation.
Consequently the only opposite-end edge is directed from a negative port
at a larger vertex to a positive port at a smaller one. -/
theorem signs (P : Perm V) : ∃ s : V → Bool,
    ∀ x, s x = s (P x) → s x = false ∧ P x ≤ x := by
  classical
  let orbit (x : V) := univ.filter (P.SameCycle x)
  have hne (x : V) : (orbit x).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  let rep (x : V) := (orbit x).min' (hne x)
  have hrep (x : V) : P.SameCycle x (rep x) :=
    (mem_filter.mp (min'_mem _ _)).2
  have rle (x : V) : rep x ≤ x := min'_le _ _ (mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩)
  have same_rep (x : V) : rep (P x) = rep x := by
    have eq : orbit (P x) = orbit x := by
      ext z
      simp only [orbit,mem_filter,mem_univ,true_and,sameCycle_apply_left]
    simp only [rep,eq]
  have reach (x : V) : ∃ k : Nat, (P ^ k) (rep x) = x :=
    (hrep x).symm.exists_nat_pow_eq
  let rank (x : V) := Nat.find (reach x)
  have hrank (x : V) : (P ^ rank x) (rep x) = x := Nat.find_spec (reach x)
  have rzero (x : V) (hx : x = rep x) : rank x = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    simpa using hx.symm
  have rstep (x : V) (h : P x ≠ rep x) : rank (P x) = rank x + 1 := by
    apply le_antisymm
    · apply Nat.find_min'
      rw [same_rep,pow_succ',mul_apply,hrank x]
    · have pos : 0 < rank (P x) := by
        by_contra hn
        have z : rank (P x) = 0 := by omega
        have q := hrank (P x)
        rw [z,pow_zero,one_apply,same_rep] at q
        exact h q.symm
      have e : (P ^ (rank (P x)-1)) (rep x) = x := by
        apply P.injective
        have q := hrank (P x)
        rw [same_rep] at q
        have hh : rank (P x) = (rank (P x)-1)+1 := by omega
        conv at q => lhs; rw [hh,pow_succ',mul_apply]
        exact q
      have le := Nat.find_min' (reach x) e
      change rank x ≤ rank (P x)-1 at le
      omega
  let s : V → Bool := fun x => decide (rank x % 2 = 1)
  refine ⟨s,?_⟩
  intro x eq
  by_cases h : P x = rep x
  · have hx : P x = rep (P x) := h.trans (same_rep x).symm
    have z := rzero (P x) hx
    have fp : s (P x) = false := by simp [s,z]
    exact ⟨eq.trans fp,h ▸ rle x⟩
  · have step := rstep x h
    have opp : s x ≠ s (P x) := by
      simp only [s,step]
      by_cases even : rank x % 2 = 1
      · have odd : (rank x + 1) % 2 ≠ 1 := by omega
        simp [even,odd]
      · have odd : (rank x + 1) % 2 = 1 := by omega
        simp [even,odd]
    exact (opp eq).elim

#print axioms signs
end CycleSigns
