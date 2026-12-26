import ChooseEven
import N2Conditional
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace FactorBridge
open Equiv Equiv.Perm PathDouble SignBridge SystemBridge N2Assembly CycleEndpoint Compatible IsoCore LatinProlong

theorem cyclic_of_full {m:Nat} (hm:1<m) (p:Equiv.Perm (Fin m))
    (hp:p.IsCycleOn Set.univ) : Cyclic m hm p := by
  let a : Fin m := ⟨0,by omega⟩
  have hu : p.IsCycleOn (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) := by simpa using hp
  have hmem : a∈(Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hcard : (Finset.univ : Finset (Fin m)).card=m := by simp
  let f : Fin m→Fin m := fun i=>(p^i.val) a
  have hf : Bij f := by
    refine ⟨?_,?_⟩
    · intro i j h
      have H: i.val ≡ j.val [MOD (Finset.univ : Finset (Fin m)).card] :=
        (hu.pow_apply_eq_pow_apply hmem).mp h
      rw [hcard] at H
      exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using H)
    · intro b
      obtain ⟨n,hn,H⟩:=hu.exists_pow_eq hmem (Finset.mem_univ b)
      exact ⟨⟨n,by omega⟩,H⟩
  refine ⟨ofBij f hf,?_⟩
  intro i
  change p ((p^i.val) a) = (p^(CyclicOrder.next hm i).val) a
  have H : p ((p^i.val) a) = (p^(i.val+1)) a := by rw [pow_succ',mul_apply]
  rw [H]
  apply (hu.pow_apply_eq_pow_apply hmem).2
  rw [hcard]
  change (i.val+1)%m = ((i.val+1)%m)%m
  exact (Nat.mod_mod _ _).symm

-- Astra's standalone theorem need only use this precise finite-cycle interface.
def Factorization : Prop :=
  ∀ (m:Nat), 1<m → ∀ g:Equiv.Perm (Fin m), sign g=1 →
    ∃ f:Equiv.Perm (Fin m), f.IsCycleOn Set.univ ∧ (g*f).IsCycleOn Set.univ

theorem remaining (factor:Factorization) : ∀ u, 7≤u → u%2=1 → Good u → Comp (2*u) := by
  intro u hu ho H
  obtain ⟨_,P,_⟩:=H
  obtain ⟨Q,hQ⟩:=ChooseEven.even_twice_odd u hu ho P
  obtain ⟨f,hf,hgf⟩:=factor (2*u) (by omega) (endPerm Q) hQ
  refine ⟨by omega,Q,f,cyclic_of_full (by omega) f hf,?_⟩
  exact cyclic_of_full (by omega) (endPerm Q*f) hgf

end FactorBridge
#print axioms FactorBridge.remaining
