import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import FlowMatching
import SymmetryFlow

namespace PrefixRange

/-- Exactly the permissible initial potential interval when the future
    increments of a segment are known. -/
theorem admissible (delta : Nat → Int) (N : Nat) (low high mn mx x : Int)
    (bounds : ∀ i ≤ N, mn ≤ delta i ∧ delta i ≤ mx)
    (atMin : ∃ i ≤ N, delta i = mn)
    (atMax : ∃ i ≤ N, delta i = mx) :
    (∀ i ≤ N, low ≤ x + delta i ∧ x + delta i ≤ high) ↔
      low - mn ≤ x ∧ x ≤ high - mx := by
  constructor
  · intro h
    obtain ⟨a, ha, hamin⟩ := atMin
    obtain ⟨b, hb, hbmax⟩ := atMax
    have h1 := (h a ha).1
    have h2 := (h b hb).2
    omega
  · rintro ⟨h1,h2⟩ i hi
    have h := bounds i hi
    omega

/-- A segment attaining the entire allowed width pins the start. -/
theorem saturated (delta : Nat → Int) (N : Nat) (low high mn mx x : Int)
    (atMin : ∃ i ≤ N, delta i = mn)
    (atMax : ∃ i ≤ N, delta i = mx)
    (width : mx - mn = high - low)
    (h : ∀ i ≤ N, low ≤ x + delta i ∧ x + delta i ≤ high) :
    x = low - mn := by
  obtain ⟨a,ha,hamin⟩ := atMin
  obtain ⟨b,hb,hbmax⟩ := atMax
  have h1 := (h a ha).1
  have h2 := (h b hb).2
  omega

open Equiv

/-- Coarse cyclic phase of a finite balanced graph is uniformly occupied:
    a successor permutation shifts each phase by one. -/
theorem phase_uniform {E : Type*} [Fintype E] [DecidableEq E]
    {k : Nat} [NeZero k] (phase : E → ZMod k) (p : Perm E)
    (hp : ∀ e, phase (p e) = phase e + 1) (a b : ZMod k) :
    SymmetryFlow.countAt (Finset.univ : Finset E) phase a =
      SymmetryFlow.countAt (Finset.univ : Finset E) phase b := by
  classical
  let q : Perm (ZMod k) := Equiv.addRight 1
  have h : ∀ e, phase (p e) = q (phase e) := hp
  have u : ∀ e : E, p e ∈ (Finset.univ : Finset E) ↔ e ∈ Finset.univ := by simp
  have H (m : Nat) : SymmetryFlow.countAt (Finset.univ : Finset E) phase ((q ^ m) a) =
      SymmetryFlow.countAt (Finset.univ : Finset E) phase a :=
    SymmetryFlow.count_pow Finset.univ p q phase u h a m
  have hpw (m : Nat) : (q ^ m) a = a + (m : ZMod k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      change a + (m : ZMod k) + 1 = a + ((m+1 : Nat) : ZMod k)
      push_cast
      ring
  have he : (q ^ (b-a).val) a = b := by
    rw [hpw, ZMod.natCast_zmod_val]
    ring
  rw [←he]
  exact (H _).symm

end PrefixRange
#print axioms PrefixRange.admissible
#print axioms PrefixRange.saturated
#print axioms PrefixRange.phase_uniform
