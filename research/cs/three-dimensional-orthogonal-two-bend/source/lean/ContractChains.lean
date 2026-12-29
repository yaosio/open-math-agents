import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic

namespace ContractChains
open Equiv Equiv.Perm
variable {T : Type*} [Fintype T] [DecidableEq T]
variable (J M : Perm T) (hj : Function.Involutive J) (hm : Function.Involutive M)
variable (mf : ∀ x, M x ≠ x)

abbrev Ends (J : Perm T) := {x : T // J x = x}

include hj hm mf in
/-- Contract alternating paths between fixed points of J. M pairs all
half-edges; J pairs the two ports of each degree-two block and fixes the
remaining endpoints. The first-return matching on the endpoints is a
fixed-point-free involution, with a positive, precisely characterized path
length for each endpoint. Any disjoint pure cycles need not be contracted. -/
theorem contract : ∃ (B : Perm (Ends J)) (len : Ends J → Nat),
    Function.Involutive B ∧ (∀ x, B x ≠ x) ∧
    ∀ x, 0 < len x ∧ (B x : T) = ((J*M)^len x) x ∧
      (∀ k, 0 < k → k < len x → J (((J*M)^k) x) ≠ ((J*M)^k) x) ∧
      len (B x) = len x ∧
      (∀ k, k ≤ len x → ((J*M)^k) (B x : T) = J (((J*M)^(len x-k)) (x : T))) ∧
      ∀ y k l, k < len x → l < len y →
        ((J*M)^k) (x : T) = ((J*M)^l) (y : T) → x = y ∧ k = l := by
  classical
  let P := J*M
  have jinv : J⁻¹ = J := by
    ext x
    apply J.injective
    simp [hj x]
  have minv : M⁻¹ = M := by
    ext x
    apply M.injective
    simp [hm x]
  have conj : J * P * J⁻¹ = P⁻¹ := by
    simp [P,jinv,minv,← mul_assoc, show J*J=1 by ext x; exact hj x]
  have commute (k : Int) : J * P ^ k = P ^ (-k) * J := by
    have q := conj_zpow (a := J) (b := P) (i := k)
    rw [conj,inv_zpow,← zpow_neg] at q
    calc
      J * P ^ k = (J * P ^ k * J⁻¹) * J := by group
      _ = P ^ (-k) * J := by rw [q]
  have commute_apply (k : Int) (x : T) :
      J ((P ^ k) x) = (P ^ (-k)) (J x) :=
    congrFun (congrArg DFunLike.coe (commute k)) x
  have poss (x : Ends J) : ∃ k : Nat, 0 < k ∧ J ((P ^ k) x) = (P ^ k) x := by
    refine ⟨orderOf P,orderOf_pos P,?_⟩
    rw [pow_orderOf_eq_one,one_apply,x.property]
  let len (x : Ends J) := Nat.find (poss x)
  have hit (x : Ends J) : 0 < len x ∧ J ((P ^ len x) x) = (P ^ len x) x :=
    Nat.find_spec (poss x)
  let next (x : Ends J) : Ends J := ⟨(P ^ len x) x,(hit x).2⟩
  have interior (x : Ends J) (k : Nat) (pos : 0 < k) (lt : k < len x) :
      J ((P ^ k) x) ≠ (P ^ k) x := by
    intro eq
    have h := Nat.find_min' (poss x) ⟨pos,eq⟩
    change len x ≤ k at h
    omega
  have reversal (x : Ends J) (k : Nat) (le : k ≤ len x) :
      (P ^ k) (next x) = J ((P ^ (len x-k)) x) := by
    change (P ^ k) ((P ^ len x) x) = J ((P ^ (len x-k)) x)
    have end_eq : (P ^ (-(len x : Int))) (x : T) = (P ^ len x) x := by
      have q := commute_apply (len x : Int) (x : T)
      rw [x.property,zpow_natCast] at q
      exact q.symm.trans (hit x).2
    rw [← zpow_natCast P k,← end_eq,← mul_apply,← zpow_add,← zpow_natCast P (len x-k),
      commute_apply,x.property]
    congr 2
    omega
  have ret (x : Ends J) : (P ^ len x) (next x) = (x : T) := by
    rw [reversal x _ le_rfl,Nat.sub_self,pow_zero,one_apply,x.property]
  have len_le (x : Ends J) : len (next x) ≤ len x := by
    apply Nat.find_min'
    refine ⟨(hit x).1,?_⟩
    rw [ret,x.property]
  have len_eq (x : Ends J) : len (next x) = len x := by
    apply le_antisymm (len_le x)
    by_contra hh
    have lt : len (next x) < len x := by omega
    have hpos := (hit (next x)).1
    have rev := reversal x (len (next x)) (len_le x)
    have fix := (hit (next x)).2
    rw [rev,hj] at fix
    exact interior x (len x - len (next x)) (by omega) (by omega) fix.symm
  have inv : Function.Involutive next := by
    intro x
    apply Subtype.ext
    change (P ^ len (next x)) (next x) = x
    rw [len_eq,ret]
  have free (x : Ends J) : next x ≠ x := by
    intro eq
    have loop : (P ^ len x) (x : T) = (x : T) := congrArg Subtype.val eq
    have pos := (hit x).1
    let k := len x / 2
    have cases : len x = 2*k ∨ len x = 2*k+1 := by dsimp [k]; omega
    rcases cases with even|odd
    · have rev := reversal x k (by dsimp [k]; omega)
      rw [eq,show len x-k=k by omega] at rev
      exact interior x k (by omega) (by omega) rev.symm
    · let y : T := (P ^ k) x
      have rev := reversal x (k+1) (by omega)
      rw [eq,show len x-(k+1)=k by omega,pow_succ',mul_apply] at rev
      change P y = J y at rev
      have mfix : M y = y := J.injective rev
      exact mf y mfix
  have separate (x y : Ends J) (k l : Nat) (hk : k < len x) (hl : l < len y)
      (eq : (P^k) (x:T) = (P^l) (y:T)) : x = y ∧ k = l := by
    have aux (x y : Ends J) (k l : Nat) (hk : k < len x)
        (eq : (P^k) (x:T) = (P^l) (y:T)) (hkl : l ≤ k) : x = y ∧ k = l := by
      have e : (P^(k-l)) (x:T) = (y:T) := by
        apply (P^l).injective
        rw [← mul_apply,← pow_add,show l+(k-l)=k by omega,eq]
      have z : k-l=0 := by
        by_contra ne
        exact interior x (k-l) (by omega) (by omega) (by rw [e,y.property])
      refine ⟨Subtype.ext (by rwa [z,pow_zero,one_apply] at e),by omega⟩
    by_cases hkl : l ≤ k
    · exact aux x y k l hk eq hkl
    · obtain ⟨a,b⟩ := aux y x l k hl eq.symm (by omega)
      exact ⟨a.symm,b.symm⟩
  let B : Perm (Ends J) := ⟨next,next,inv,inv⟩
  exact ⟨B,len,inv,free,fun x => ⟨(hit x).1,rfl,interior x,len_eq x,reversal x,separate x⟩⟩

#print axioms contract
end ContractChains
