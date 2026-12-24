import MatchingOpening
import Mathlib.Data.Fin.SuccPred
namespace SelectionProjection
open Finset

def isolated {n : ℕ} (P : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ∀ y, ¬P x y ∧ ¬P y x

def paired {n : ℕ} (P : Fin n → Fin n → Prop) (x : Fin n) : Prop :=
  ∃ y, P x y ∨ P y x

theorem paired_or_isolated {n : ℕ} (P : Fin n → Fin n → Prop) (x : Fin n) :
    paired P x ∨ isolated P x := by
  classical
  by_cases h : paired P x
  · exact Or.inl h
  · exact Or.inr (fun y => ⟨fun hp=>h ⟨y,Or.inl hp⟩,fun hp=>h ⟨y,Or.inr hp⟩⟩)

theorem MatchingPrefix.irrefl {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) : ∀ i, ¬P i i := by
  induction h with
  | nil => simp
  | pair h x y hne hx hy ih =>
    intro i hi
    rcases hi with hi|⟨hi,hj⟩
    · exact ih i hi
    · exact hne (hi.symm.trans hj)

theorem MatchingPrefix.noChain {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) : ∀ i j l, P i j → P j l → False := by
  induction h with
  | nil => simp
  | pair h x y hne hx hy ih =>
    intro i j l hij hjl
    rcases hij with hij|⟨rfl,rfl⟩ <;> rcases hjl with hjl|⟨hh,rfl⟩
    · exact ih _ _ _ hij hjl
    · exact (hx i).2 (hh ▸ hij)
    · exact (hy l).1 hjl
    · exact hne hh.symm

theorem MatchingPrefix.uniqueNeighbor {n t : ℕ} {P : Fin n → Fin n → Prop}
    (h : MatchingPrefix P t) :
    ∀ i j l, (P i j ∨ P j i) → (P i l ∨ P l i) → j=l := by
  induction h with
  | nil => simp
  | @pair P0 t0 h x y hne hx hy ih =>
    intro i j l hij hil
    by_cases hi : i=x
    · subst i
      have hj : j=y := by
        rcases hij with ⟨h|⟨_,h⟩⟩ | ⟨h|⟨_,h⟩⟩
        · exact False.elim ((hx j).1 h)
        · exact h
        · exact False.elim ((hx j).2 h)
        · exact False.elim (hne h)
      have hl : l=y := by
        rcases hil with ⟨h|⟨_,h⟩⟩ | ⟨h|⟨_,h⟩⟩
        · exact False.elim ((hx l).1 h)
        · exact h
        · exact False.elim ((hx l).2 h)
        · exact False.elim (hne h)
      exact hj.trans hl.symm
    by_cases hi' : i=y
    · subst i
      have hj : j=x := by
        rcases hij with ⟨h|⟨h,_⟩⟩ | ⟨h|⟨h,_⟩⟩
        · exact False.elim ((hy j).1 h)
        · exact False.elim (hne h.symm)
        · exact False.elim ((hy j).2 h)
        · exact h
      have hl : l=x := by
        rcases hil with ⟨h|⟨h,_⟩⟩ | ⟨h|⟨h,_⟩⟩
        · exact False.elim ((hy l).1 h)
        · exact False.elim (hne h.symm)
        · exact False.elim ((hy l).2 h)
        · exact h
      exact hj.trans hl.symm
    · have hj : P0 i j ∨ P0 j i := by
        rcases hij with ⟨h|⟨h,_⟩⟩ | ⟨h|⟨_,h⟩⟩
        · exact Or.inl h
        · exact False.elim (hi h)
        · exact Or.inr h
        · exact False.elim (hi' h)
      have hl : P0 i l ∨ P0 l i := by
        rcases hil with ⟨h|⟨h,_⟩⟩ | ⟨h|⟨_,h⟩⟩
        · exact Or.inl h
        · exact False.elim (hi h)
        · exact Or.inr h
        · exact False.elim (hi' h)
      exact ih _ _ _ hj hl

noncomputable def deleteKeep {n : ℕ} (x : Fin (n+1)) (i : Fin (n+1)) : Option (Fin n) :=
  if h : i=x then none else some (Classical.choose (Fin.exists_succAbove_eq h))

theorem deleteKeep_ret {n : ℕ} (x : Fin (n+1)) (j : Fin n) :
    deleteKeep x (x.succAbove j) = some j := by
  let hh := Fin.succAbove_ne x j
  unfold deleteKeep
  rw [dif_neg hh]
  congr 1
  apply Fin.succAbove_right_injective
  exact Classical.choose_spec (Fin.exists_succAbove_eq hh)

theorem deleteKeep_back {n : ℕ} (x i : Fin (n+1)) (j : Fin n)
    (h : deleteKeep x i = some j) : x.succAbove j = i := by
  unfold deleteKeep at h
  split at h
  · contradiction
  · rename_i hne
    have he := Option.some.inj h
    rw [←he]
    exact Classical.choose_spec (Fin.exists_succAbove_eq hne)

theorem deleteKeep_none {n : ℕ} (x i : Fin (n+1)) :
    deleteKeep x i = none ↔ i=x := by
  unfold deleteKeep
  split <;> simp_all

noncomputable def deleteCut {n : ℕ} (x : Fin (n+1)) (lower : Bool) : Cut (n+1) n where
  D := if lower then {x} else ∅
  U := if lower then ∅ else {x}
  keep := deleteKeep x
  embed := x.succAbove
  disjoint := by cases lower <;> simp
  retained i := by rw [ne_eq,deleteKeep_none]; cases lower <;> simp
  ret := deleteKeep_ret x
  back := deleteKeep_back x
  card := by cases lower <;> simp <;> omega

def restrictKey {n : ℕ} (P : Fin (n+1) → Fin (n+1) → Prop)
    (x : Fin (n+1)) (i j : Fin n) : Prop :=
  P (x.succAbove i) (x.succAbove j)

theorem MatchingPrefix.restrictKey {n t : ℕ} {P : Fin (n+1) → Fin (n+1) → Prop}
    (h : MatchingPrefix P t) (x : Fin (n+1)) :
    ∃ s, MatchingPrefix (SelectionProjection.restrictKey P x) s ∧
      (paired P x → s+1=t) ∧ (isolated P x → s=t) := by
  induction h with
  | nil =>
    refine ⟨0,?_,?_,?_⟩
    · exact MatchingPrefix.nil
    · rintro ⟨y,h|h⟩ <;> contradiction
    · simp
  | @pair P0 t0 h i j hne hi hj ih =>
    obtain ⟨s,hs,hp,hu⟩ := ih
    by_cases hxi : x=i
    · subst i
      have he : SelectionProjection.restrictKey (leftBranch P0 x j) x = SelectionProjection.restrictKey P0 x := by
        funext a b;apply propext
        simp [SelectionProjection.restrictKey,leftBranch,Fin.succAbove_ne]
      refine ⟨s,(by rw [he]; exact hs),?_ ,?_⟩
      · intro _
        rw [hu hi]
      · intro h
        exact False.elim ((h j).1 (Or.inr ⟨rfl,rfl⟩))
    by_cases hxj : x=j
    · subst j
      have he : SelectionProjection.restrictKey (leftBranch P0 i x) x = SelectionProjection.restrictKey P0 x := by
        funext a b;apply propext
        simp [SelectionProjection.restrictKey,leftBranch,Fin.succAbove_ne]
      refine ⟨s,(by rw [he]; exact hs),?_ ,?_⟩
      · intro _
        rw [hu hj]
      · intro h
        exact False.elim ((h i).2 (Or.inr ⟨rfl,rfl⟩))
    · obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (x:=i) (y:=x) (fun h => hxi h.symm)
      obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq (x:=j) (y:=x) (fun h => hxj h.symm)
      have hab : a ≠ b := by intro hab; subst b; exact hne (ha.symm.trans hb)
      have hia : isolated (SelectionProjection.restrictKey P0 x) a := by
        intro y
        simp only [SelectionProjection.restrictKey,ha]
        exact hi (x.succAbove y)
      have hjb : isolated (SelectionProjection.restrictKey P0 x) b := by
        intro y
        simp only [SelectionProjection.restrictKey,hb]
        exact hj (x.succAbove y)
      have he : SelectionProjection.restrictKey (leftBranch P0 i j) x =
          leftBranch (SelectionProjection.restrictKey P0 x) a b := by
        funext u v;apply propext
        simp [SelectionProjection.restrictKey,leftBranch,←ha,←hb,Fin.succAbove_right_injective.eq_iff]
      refine ⟨s+1,?_,?_,?_⟩
      · rw [he]
        exact MatchingPrefix.pair hs a b hab hia hjb
      · intro hx
        obtain ⟨y,hy⟩ := hx
        have hp' : paired P0 x := by
          rcases hy with ⟨h|⟨h,_⟩⟩ | ⟨h|⟨_,h⟩⟩
          · exact ⟨y,Or.inl h⟩
          · exact False.elim (hxi h)
          · exact ⟨y,Or.inr h⟩
          · exact False.elim (hxj h)
        have := hp hp'
        omega
      · intro h'
        have hu' : isolated P0 x := fun y => ⟨fun h=>(h' y).1 (Or.inl h),fun h=>(h' y).2 (Or.inl h)⟩
        exact congrArg (fun z=>z+1) (hu hu')

#print axioms MatchingPrefix.restrictKey
end SelectionProjection
