import FiveOrbitCertificate
import Mathlib.Tactic
namespace FiveCoreRows
open Equiv Equiv.Perm FiveRegister FiveOrbitCertificate
set_option maxHeartbeats 0

structure CoreRows (n m:Nat) where
  state : Fin m → State n
  inj : Function.Injective state
  next : Fin m → Fin m
  prev : Fin m → Fin m
  left : ∀ i,prev (next i)=i
  right : ∀ i,next (prev i)=i
  stable : ∀ i,∃ j,state j=F n (state i)
  rank : Fin m → Nat
  color : Fin m → Fin 5 → Int

noncomputable def find {n m:Nat} (D:CoreRows n m) (x:State n):Option (Fin m):=by
  classical
  exact if h:∃i,D.state i=x then some (Classical.choose h) else none

theorem find_state {n m:Nat} (D:CoreRows n m) (i:Fin m):
    find D (D.state i)=some i:=by
  classical
  unfold find
  split
  · rename_i h
    congr 1
    exact D.inj (Classical.choose_spec h)
  · rename_i H
    exact False.elim (H ⟨i,rfl⟩)

theorem find_some {n m:Nat} {D:CoreRows n m} {x:State n} {i:Fin m}
    (h:find D x=some i):D.state i=x:=by
  unfold find at h
  split at h
  · rename_i H
    have E:=Option.some.inj h
    subst i;exact Classical.choose_spec H
  · contradiction

theorem find_none {n m:Nat} {D:CoreRows n m} {x:State n}:
    find D x=none ↔ ∀i,D.state i≠x:=by
  classical
  constructor
  · intro h i E
    rw [←E,find_state] at h;contradiction
  · intro H
    cases E:find D x with
    | none=>rfl
    | some i=>exact False.elim (H i (find_some E))

noncomputable def f {n m:Nat} (D:CoreRows n m) (x:State n):State n:=
  match find D x with
  | some i=>D.state (D.next i)
  | none=>F n x

noncomputable def g {n m:Nat} (D:CoreRows n m) (x:State n):State n:=
  match find D x with
  | some i=>D.state (D.prev i)
  | none=>(F n).symm x

theorem stable_iff {n m:Nat} (D:CoreRows n m) (x:State n):
    (∃ i,D.state i=F n x)↔∃i,D.state i=x:=by
  classical
  let S:Finset (State n):=Finset.univ.image D.state
  have H:∀ t∈S,F n t∈S:=by
    intro t ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨j,E⟩:=D.stable i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,E⟩
  have E:S.image (F n)=S:=by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ht
      exact H u hu
    · rw [Finset.card_image_of_injective _ (F n).injective]
  constructor
  · rintro ⟨i,hi⟩
    have hx:F n x∈S:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩
    rw [←E] at hx
    obtain ⟨u,hu,Eu⟩:=Finset.mem_image.mp hx
    have U:u=x:=(F n).injective Eu
    rw [U] at hu
    obtain ⟨j,_,Ej⟩:=Finset.mem_image.mp hu
    exact ⟨j,Ej⟩
  · rintro ⟨i,rfl⟩;exact D.stable i

noncomputable def perm {n m:Nat} (D:CoreRows n m):Perm (State n) where
  toFun:=f D
  invFun:=g D
  left_inv:=by
    intro x
    unfold f
    cases H:find D x with
    | some i=>
      simp [g,find_state,D.left,find_some H]
    | none=>
      have P:find D (F n x)=none:=by
        apply find_none.mpr
        intro i E
        obtain ⟨j,J⟩:=(stable_iff D x).1 ⟨i,E⟩
        exact (find_none.mp H) j J
      change g D (F n x)=x
      unfold g
      rw [P]
      exact (F n).symm_apply_apply x
  right_inv:=by
    intro x
    unfold g
    cases H:find D x with
    | some i=>
      simp [f,find_state,D.right,find_some H]
    | none=>
      have P:find D ((F n).symm x)=none:=by
        apply find_none.mpr
        intro i E
        obtain ⟨j,J⟩:=(stable_iff D ((F n).symm x)).2 ⟨i,E⟩
        rw [Equiv.apply_symm_apply] at J
        exact (find_none.mp H) j J
      simp [f,P]

noncomputable def core {n m:Nat} (D:CoreRows n m):Core n:=
  ⟨fun x=>(find D x).isSome,perm D,
    fun x=>match find D x with |some i=>D.rank i|none=>0,
    fun x=>match find D x with |some i=>D.color i|none=>fun _=>0⟩

theorem mem_core {n m:Nat} (D:CoreRows n m) (x:State n):
    x∈C (core D)↔∃i,D.state i=x:=by
  rw [mem_C]
  change (find D x).isSome=true↔_
  constructor
  · intro h
    obtain ⟨i,H⟩:=Option.isSome_iff_exists.mp h
    exact ⟨i,find_some H⟩
  · rintro ⟨i,rfl⟩;simp [find_state]

theorem core_state {n m:Nat} (D:CoreRows n m) (i:Fin m):
    D.state i∈C (core D) ∧ (core D).p (D.state i)=D.state (D.next i) ∧
      (core D).rank (D.state i)=D.rank i ∧ (core D).color (D.state i)=D.color i:=by
  refine ⟨(mem_core D _).2 ⟨i,rfl⟩,?_⟩
  change f D (D.state i)=D.state (D.next i)∧_∧_
  simp [f,core,find_state]

theorem core_stable {n m:Nat} (D:CoreRows n m):
    ∀x,F n x∈C (core D)↔x∈C (core D):=by
  intro x;rw [mem_core,mem_core];exact stable_iff D x

theorem core_outside {n m:Nat} (D:CoreRows n m) {x:State n}
    (hx:x∉C (core D)):(core D).p x=F n x:=by
  have H:find D x=none:=find_none.mpr (fun i h=>hx ((mem_core D x).2 ⟨i,h⟩))
  change f D x=_
  simp [f,H]

theorem core_maps {n m:Nat} (D:CoreRows n m) {x:State n}
    (hx:x∈C (core D)):(core D).p x∈C (core D):=by
  obtain ⟨i,rfl⟩:=(mem_core D x).1 hx
  rw [(core_state D i).2.1]
  exact (core_state D (D.next i)).1

end FiveCoreRows
#print axioms FiveCoreRows.core_stable
#print axioms FiveCoreRows.core_maps
