import GenericReservoirFinal
import Mathlib.Tactic
namespace GenericUniformSafe
open Equiv Equiv.Perm GenericRegister GenericReservoirSafe
theorem hist_bound {n k:Nat} (s:State n k) (a:Fin (k+1)):0≤hist s a∧hist s a≤n+1:=by
  unfold hist
  refine ⟨Finset.sum_nonneg (fun i _=>by split <;> omega),?_⟩
  calc
    _≤∑ _i:Fin (n+1),(1:Int):=Finset.sum_le_sum (fun i _=>by split <;> omega)
    _=_:=by simp
theorem hist_top {n k:Nat} (s:State n k) (a:Fin (k+1)) (h:hist s a=n+1):s=fun _=>a:=by
  funext i
  by_contra! hno
  have Hcard:((Finset.univ.filter (fun j:Fin (n+1)=>s j=a)).card:Int)=n+1:=by simpa [hist] using h
  have Hsub:(Finset.univ.filter (fun j:Fin (n+1)=>s j=a))⊆Finset.univ.erase i:=by
    intro j hj;simp at hj
    exact Finset.mem_erase.mpr ⟨fun he=>by subst j;exact hno hj,Finset.mem_univ _⟩
  have Hle:=Finset.card_le_card Hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i)] at Hle
  simp at Hle;omega

/-- Every nonconstant word has a safe uniform buffer, independently
    of whether its orbit is free. Thus an ordinary uniform orbit needs
    only to have a key distinct from the pure-word orbit. -/
theorem uniform_safe {n k:Nat} (s:State n k) (h:∀ a,s≠fun _=>a):
    Safe s (fun _=>1):=by
  refine ⟨fun a=>by change 0≤(1:Int);omega,by simp,?_,?_⟩
  · intro a
    have H:=hist_bound s a
    have E:hist s a≠n+1:=fun E=>h a (hist_top s a E)
    change 0≤hist s a+1 ∧ hist s a+1≤n+1
    omega
  · intro a j hj hjk
    have H:∑ b∈interval a j,hist s b≤(n+1:Int):=by
      rw [←hist_total s]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _=>hist_nonneg s b)
    have H0:0≤∑ b∈interval a j,hist s b:=Finset.sum_nonneg (fun b _=>hist_nonneg s b)
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    omega

theorem pure_same {n k:Nat} (a:Fin (k+1)):
    (F n k).SameCycle (fun _=>0) (fun _=>a):=by
  have E:translate (fun _=>0:State n k) a=(fun _=>a):=by funext i;simp [translate]
  rw [←E];exact translate_cycle _ _

theorem uniform_orbit_safe {n k:Nat} {s t:State n k}
    (hs:¬(F n k).SameCycle (fun _=>0) s) (ht:(F n k).SameCycle s t):
    Safe t (fun _=>1):=by
  apply uniform_safe
  intro a E
  apply hs
  rw [E] at ht
  exact (pure_same a).trans ht.symm
end GenericUniformSafe
#print axioms GenericUniformSafe.uniform_orbit_safe
