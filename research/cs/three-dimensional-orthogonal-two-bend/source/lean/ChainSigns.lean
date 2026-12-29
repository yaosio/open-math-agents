import ContractChains
import Mathlib.Tactic

namespace ChainSigns
open Equiv Equiv.Perm ContractChains
variable {T : Type*} [Fintype T] [DecidableEq T]
variable (J M : Perm T) (hj : Function.Involutive J) (hm : Function.Involutive M)
variable (mf : ∀ x, M x ≠ x)

include hj hm mf in
/-- Extend an arbitrary assignment of signs to the compressed matching:
degree-two blocks take negative precisely on chains whose two ends are
negative, and positive otherwise. A pure cycle is positive. All original
edges between degree-two blocks have equal signs, and no positive terminal
is adjacent to a negative degree-two block. -/
theorem extend :
    ∃ (B : Perm (Ends J)) (len : Ends J → Nat), Function.Involutive B ∧
    (∀ x, B x ≠ x) ∧
    (∀ x, 0 < len x ∧ (B x : T) = ((J*M)^len x) (x : T)) ∧
    ∀ sig : Ends J → Bool, ∃ s : T → Bool,
      (∀ x : Ends J, s x = sig x) ∧
      (∀ x, J x ≠ x → s (J x) = s x) ∧
      (∀ x, J x ≠ x → J (M x) ≠ M x → s (M x) = s x) ∧
      (∀ x : Ends J, J (M x) ≠ M x → s x = true → s (M x) = true) ∧
      ∀ x : Ends J, J (M x) = M x → (B x : T) = M x := by
  classical
  obtain ⟨B,len,bi,bf,hall⟩ := ContractChains.contract J M hj hm mf
  let P := J*M
  have ret (x : Ends J) : (B x : T) = (P^len x) (x:T) := (hall x).2.1
  have pos (x : Ends J) : 0 < len x := (hall x).1
  have inside (x : Ends J) (k : Nat) (hk : 0 < k) (hl : k < len x) :
      J ((P^k) (x:T)) ≠ (P^k) (x:T) := (hall x).2.2.1 k hk hl
  have lens (x : Ends J) : len (B x) = len x := (hall x).2.2.2.1
  have rev (x : Ends J) (k : Nat) (hk : k ≤ len x) :
      (P^k) (B x:T) = J ((P^(len x-k)) (x:T)) := (hall x).2.2.2.2.1 k hk
  have sep (x y : Ends J) (k l : Nat) (hk : k < len x) (hl : l < len y)
      (e : (P^k) (x:T) = (P^l) (y:T)) : x = y ∧ k = l :=
    (hall x).2.2.2.2.2 y k l hk hl e
  have Papp (x : T) : P x = J (M x) := rfl
  have Mapp (x : T) : M x = J (P x) := by rw [Papp,hj]
  have direct (x : Ends J) (h : J (M x) = M x) : len x = 1 := by
    by_contra ne
    have hlt : 1 < len x := by have := pos x; omega
    have bad := inside x 1 (by decide) hlt
    rw [pow_one,Papp,h] at bad
    exact bad h
  refine ⟨B,len,bi,bf,fun x => ⟨pos x,ret x⟩,?_⟩
  intro sig
  let bad (z : T) := ∃ x : Ends J, ∃ k : Nat,
    0 < k ∧ k < len x ∧ (P^k) (x:T) = z ∧ sig x = false ∧ sig (B x) = false
  let s (z : T) : Bool := if h : J z = z then sig ⟨z,h⟩ else !decide (bad z)
  have badJ (z : T) : bad z → bad (J z) := by
    rintro ⟨x,k,kp,kl,e,sa,sb⟩
    refine ⟨B x,len x-k,by omega,by rw [lens]; omega,?_,sb,?_⟩
    · rw [rev x _ (by omega),show len x-(len x-k)=k by omega,e]
    · rw [bi x]
      exact sa
  have iffJ (z : T) : bad z ↔ bad (J z) :=
    ⟨badJ z,fun h => by have q := badJ (J z) h; rwa [hj] at q⟩
  have Mneg (z : T) (nz : J z ≠ z) (nm : J (M z) ≠ M z) : bad z → bad (M z) := by
    rintro ⟨x,k,kp,kl,e,sa,sb⟩
    have step : (P^(k+1)) (x:T) = J (M z) := by rw [pow_succ',mul_apply,e,Papp]
    have strict : k+1 < len x := by
      by_contra ne
      have eq : k+1 = len x := by omega
      rw [eq,← ret] at step
      have prop := (B x).property
      rw [step,hj] at prop
      exact nm prop.symm
    have h : bad (J (M z)) := ⟨x,k+1,by omega,strict,step,sa,sb⟩
    exact (iffJ (M z)).mpr h
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro x
    simp [s,x.property]
  · intro x nx
    have nJ : J (J x) ≠ J x := fun h => nx ((hj x).symm.trans h).symm
    simp [s,nx,nJ,← iffJ x]
  · intro x nx nm
    have eq : bad (M x) ↔ bad x := ⟨fun h => by
      have m := Mneg (M x) nm (by simpa [hm x] using nx) h
      rwa [hm x] at m,Mneg x nx nm⟩
    simp [s,nx,nm,eq]
  · intro x nx hp
    have sx : sig x = true := by simpa [s,x.property] using hp
    by_contra neg
    have hbad : bad (M x) := by
      simp [s,nx] at neg
      exact neg
    obtain ⟨y,k,kp,kl,e,sy,sby⟩ := hbad
    have lt : 1 < len x := by
      by_contra hh
      have eq : len x = 1 := by have := pos x; omega
      have retx := ret x
      rw [eq,pow_one,Papp] at retx
      have prop := (B x).property
      rw [retx,hj] at prop
      exact nx prop.symm
    have q : (P^(len x-1)) (B x:T) = M x := by
      rw [rev x _ (by omega),show len x-(len x-1)=1 by omega,pow_one,Papp,hj]
    have eq := (sep y (B x) k (len x-1) kl (by rw [lens]; omega) (e.trans q.symm)).1
    rw [eq,bi x,sx] at sby
    contradiction
  · intro x h
    rw [ret,direct x h,pow_one,Papp,h]

#print axioms extend
end ChainSigns
