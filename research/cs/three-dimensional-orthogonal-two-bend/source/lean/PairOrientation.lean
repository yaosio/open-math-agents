import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic

namespace PairOrientation
open Equiv Equiv.Perm Finset
variable {T : Type*} [Fintype T] [LinearOrder T]

/-- Two fixed-point-free involutions on a finite set admit a common
two-coloring with both involutions reversing colors. In a half-edge graph
the local pairing and edge pairing are the two involutions. -/
theorem orient (A B : Perm T)
    (ha : Function.Involutive A) (hb : Function.Involutive B)
    (hfa : ∀ x, A x ≠ x) (hfb : ∀ x, B x ≠ x) :
    ∃ s : T → Bool, (∀ x, s (A x) = !s x) ∧ ∀ x, s (B x) = !s x := by
  classical
  let P := A * B
  have ainv : A⁻¹ = A := by
    ext x
    apply A.injective
    simp [ha x]
  have binv : B⁻¹ = B := by
    ext x
    apply B.injective
    simp [hb x]
  have conj : A * P * A⁻¹ = P⁻¹ := by
    simp [P, mul_assoc, ainv, binv, ← mul_assoc, show A * A = 1 by ext x; exact ha x]
  have commute (k : Int) : A * P ^ k = P ^ (-k) * A := by
    have q := conj_zpow (a := A) (b := P) (i := k)
    rw [conj, inv_zpow, ← zpow_neg] at q
    calc
      A * P ^ k = (A * P ^ k * A⁻¹) * A := by group
      _ = P ^ (-k) * A := by rw [q]
  have apply_commute (k : Int) (x : T) :
      A ((P ^ k) x) = (P ^ (-k)) (A x) := congrFun (congrArg DFunLike.coe (commute k)) x
  have Papply (x : T) : P x = A (B x) := rfl
  have Bapply (x : T) : B x = A (P x) := by simp [Papply,ha x,ha (B x)]
  have dis (x : T) : ¬ P.SameCycle x (A x) := by
    rintro ⟨k,hk⟩
    let t := k / 2
    have two : k = 2*t ∨ k = 2*t+1 := by
      dsimp [t]
      omega
    rcases two with h|h
    · have q : A ((P ^ t) x) = (P ^ t) x := by
        rw [apply_commute, ← hk, ← mul_apply, ← zpow_add]
        congr 2
        omega
      exact hfa _ q
    · have q : B ((P ^ t) x) = (P ^ t) x := by
        rw [Bapply]
        have step : P ((P ^ t) x) = (P ^ (1+t)) x := by
          rw [zpow_add, zpow_one, mul_apply]
          rfl
        rw [step, apply_commute, ← hk, ← mul_apply, ← zpow_add]
        congr 2
        omega
      exact hfb _ q
  let orbit (x : T) := univ.filter (P.SameCycle x)
  have nonempty (x : T) : (orbit x).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  let rep (x : T) : T := (orbit x).min' (nonempty x)
  have memrep (x : T) : P.SameCycle x (rep x) :=
    (mem_filter.mp (min'_mem _ _)).2
  have rep_eq {x y : T} (h : P.SameCycle x y) : rep x = rep y := by
    have he : orbit x = orbit y := by
      ext z
      simp only [orbit,mem_filter,mem_univ,true_and]
      exact ⟨h.symm.trans,h.trans⟩
    simp only [rep,he]
  have rep_ne (x : T) : rep x ≠ rep (A x) := by
    intro h
    exact dis x ((memrep x).trans (h.symm ▸ (memrep (A x)).symm))
  have repP (x : T) : rep (P x) = rep x :=
    rep_eq ((SameCycle.refl P x).apply_left)
  let s : T → Bool := fun x => decide (rep x < rep (A x))
  have opposite (x : T) : decide (rep (A x) < rep x) = !decide (rep x < rep (A x)) := by
    rcases lt_or_gt_of_ne (rep_ne x) with h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]
  have flipA (x : T) : s (A x) = !s x := by
    simpa only [s,ha x] using opposite x
  have flipB (x : T) : s (B x) = !s x := by
    have h1 : rep (A (B x)) = rep x := repP x
    have h2 : rep (B x) = rep (A x) := by
      have q := repP (B x)
      rw [Papply,hb x] at q
      exact q.symm
    simpa only [s,h1,h2] using opposite x
  exact ⟨s,flipA,flipB⟩

#print axioms orient
end PairOrientation
