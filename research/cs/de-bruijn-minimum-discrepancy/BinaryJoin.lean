import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace BinaryJoin
open Equiv Equiv.Perm
variable {A:Type} [Fintype A] [DecidableEq A]

def ReachOn (p:Perm A) (S:Finset A) : Prop :=
  ∀ P:A→Prop, (∀ x∈S, P x → P (p x)) → ∀ x∈S, ∀ y∈S, P x → P y

theorem cycle_reach {p:Perm A} {S:Finset A} (h:p.IsCycleOn (↑S:Set A)) : ReachOn p S := by
  intro P st x hx y hy hp
  obtain ⟨n,hn,H⟩:=h.exists_pow_eq hx hy
  rw [←H]
  have Hmem : ∀ n:Nat, (p^n) x∈S := by
    intro n
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',mul_apply]
      exact h.1.mapsTo ih
  clear H hn
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply]
    exact st _ (Hmem n) ih

theorem reach_cycle {p:Perm A} {S:Finset A}
    (h:p.IsCycleOn (↑S:Set A) ∨ Set.BijOn p (↑S:Set A) (↑S:Set A)) (hr:ReachOn p S) :
    p.IsCycleOn (↑S:Set A) := by
  rcases h with h|h
  · exact h
  · refine ⟨h,?_⟩
    intro x hx y hy
    exact hr (p.SameCycle x) (fun _ _ H=>H.apply_right) x hx y hy SameCycle.rfl

-- Joining two disjoint cycles with a transposition at one vertex in each.
theorem join {p:Perm A} {S T:Finset A} (hS:p.IsCycleOn (↑S:Set A))
    (hT:p.IsCycleOn (↑T:Set A)) (dis:Disjoint S T) {a b:A} (ha:a∈S) (hb:b∈T) :
    (p*swap a b).IsCycleOn (↑(S∪T):Set A) := by
  have aT:a∉T := fun h=>Finset.disjoint_left.mp dis ha h
  have bS:b∉S := fun h=>Finset.disjoint_left.mp dis h hb
  have ab:a≠b := fun h=>bS (h ▸ ha)
  have pU : Set.BijOn p (↑(S∪T):Set A) (↑(S∪T):Set A) := by
    simpa using hS.1.union hT.1
  have sU : Set.BijOn (swap a b) (↑(S∪T):Set A) (↑(S∪T):Set A) :=
    bijOn_swap (by simp [ha]) (by simp [hb])
  apply reach_cycle (Or.inr (by simpa [mul_apply] using pU.comp sU))
  intro P step x hx y hy px
  simp only [mul_apply] at step
  have hEq : P a ↔ P b := by
    constructor
    · intro H
      have Hpb : P (p b) := by simpa using step a (by simp [ha]) H
      apply cycle_reach hT (fun z=>P z) (fun z hz hpz=>?_ ) (p b) (hT.1.mapsTo hb) b hb Hpb
      -- To reach b, allow a stopped predicate; assuming b is not in P, there is no exceptional point.
      by_cases e:z=b
      · subst z
        exact Hpb
      · have nzA:z≠a := fun he=>aT (he ▸ hz)
        have H:=step z (by simp [hz]) hpz
        rwa [swap_apply_of_ne_of_ne nzA e] at H
    · intro H
      have Hpa : P (p a) := by simpa using step b (by simp [hb]) H
      apply cycle_reach hS P (fun z hz hpz=>?_ ) (p a) (hS.1.mapsTo ha) a ha Hpa
      by_cases e:z=a
      · subst z; exact Hpa
      · have H := step z (by simp [hz]) hpz
        have nzB:z≠b := fun he=>bS (he ▸ hz)
        rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepS : ∀ z∈S, P z → P (p z) := by
    intro z hz hpz
    by_cases e:z=a
    · subst z
      simpa using step b (by simp [hb]) (hEq.mp hpz)
    · have nzB:z≠b := fun he=>bS (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne e nzB] at H
  have stepT : ∀ z∈T, P z → P (p z) := by
    intro z hz hpz
    by_cases e:z=b
    · subst z
      simpa using step a (by simp [ha]) (hEq.mpr hpz)
    · have nzA:z≠a := fun he=>aT (he ▸ hz)
      have H:=step z (by simp [hz]) hpz
      rwa [swap_apply_of_ne_of_ne nzA e] at H
  have Pa : P a := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact cycle_reach hS P stepS x hx a ha px
    · exact hEq.mpr (cycle_reach hT P stepT x hx b hb px)
  rcases Finset.mem_union.mp hy with hy|hy
  · exact cycle_reach hS P stepS a ha y hy Pa
  · exact cycle_reach hT P stepT b hb y hy (hEq.mp Pa)

end BinaryJoin
#print axioms BinaryJoin.join
