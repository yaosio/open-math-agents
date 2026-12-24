import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Basic
namespace SelectionProjection

def lowerIdeal {α : Type*} (P : α → α → Prop) (J : Finset α) : Prop :=
  ∀ a b, P a b → b ∈ J → a ∈ J

def upperFilter {α : Type*} (P : α → α → Prop) (J : Finset α) : Prop :=
  ∀ a b, P a b → a ∈ J → b ∈ J

def downClosure {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → Prop)
    [DecidableRel P] (x : α) : Finset α :=
  insert x (Finset.univ.filter (fun y => P y x))

def upClosure {α : Type*} [Fintype α] [DecidableEq α] (P : α → α → Prop)
    [DecidableRel P] (x : α) : Finset α :=
  insert x (Finset.univ.filter (P x))

/-- Branch on a single undecided key. All possible lower ideals are
partitioned by including its entire down-closure or excluding its
entire up-closure. No duplicates and no missed ideals. -/
theorem ideal_branch_iff {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Prop) [DecidableRel P]
    (I E J : Finset α) (x : α) (hJ : lowerIdeal P J) :
    (I ⊆ J ∧ Disjoint J E) ↔
      ((I ∪ downClosure P x ⊆ J) ∧ Disjoint J E) ∨
      ((I ⊆ J) ∧ Disjoint J (E ∪ upClosure P x)) := by
  constructor
  · rintro ⟨hI,hE⟩
    by_cases hx : x ∈ J
    · left
      refine ⟨Finset.union_subset hI ?_,hE⟩
      intro y hy
      simp only [downClosure,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and] at hy
      rcases hy with rfl|h
      · exact hx
      · exact hJ y x h hx
    · right
      refine ⟨hI,Finset.disjoint_left.mpr ?_⟩
      intro y hy h
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.disjoint_left.mp hE hy h)
      · simp only [upClosure,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and] at h
        rcases h with rfl|h
        · exact hx hy
        · exact hx (hJ x y h hy)
  · rintro (⟨hI,hE⟩|⟨hI,hE⟩)
    · exact ⟨fun y hy=>hI (Finset.mem_union_left _ hy),hE⟩
    · refine ⟨hI,Finset.disjoint_left.mpr ?_⟩
      intro y hy h
      exact Finset.disjoint_left.mp hE hy (Finset.mem_union_left _ h)

theorem ideal_branch_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → α → Prop) [DecidableRel P]
    (I E J : Finset α) (x : α) :
    ¬ ((I ∪ downClosure P x ⊆ J) ∧ Disjoint J (E ∪ upClosure P x)) := by
  rintro ⟨hI,hE⟩
  have hxD : x ∈ downClosure P x := by simp [downClosure]
  have hxU : x ∈ upClosure P x := by simp [upClosure]
  exact Finset.disjoint_left.mp hE (hI (Finset.mem_union_right _ hxD)) (Finset.mem_union_right _ hxU)

#print axioms ideal_branch_iff
#print axioms ideal_branch_disjoint
end SelectionProjection
