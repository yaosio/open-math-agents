import PathDouble

namespace PairedRows
open PathDouble LatinProlong CycleSplice

def paired {A : Type} (g : A → A) : List A → List (Sum A A)
  | [] => []
  | a::l => .inr (g a) :: .inl a :: paired g l

@[simp] theorem paired_head {A : Type} (g : A→A) (a : A) (l : List A) :
    (paired g (a::l)).head? = some (.inr (g a)) := rfl

theorem paired_last {A : Type} (g : A→A) (l : List A) :
    (paired g l).getLast? = l.getLast?.map Sum.inl := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [paired,List.getLast?_cons_cons]
      simpa only [paired,List.getLast?_cons_cons] using ih

theorem inl_mem {A : Type} (g : A→A) (a : A) (l : List A) :
    Sum.inl a ∈ paired g l ↔ a ∈ l := by
  induction l with
  | nil => simp [paired]
  | cons b l ih => simp [paired,ih]

theorem inr_mem {A : Type} (g : A→A) (b : A) (l : List A) :
    Sum.inr b ∈ paired g l ↔ ∃ a, a∈l ∧ g a=b := by
  induction l with
  | nil => simp [paired]
  | cons a l ih =>
    simp [paired,ih,eq_comm]

theorem nodup {A : Type} (g : A→A) (hg : Function.Injective g) (l : List A) (hl : l.Nodup) :
    (paired g l).Nodup := by
  induction l with
  | nil => simp [paired]
  | cons a l ih =>
    have h := List.nodup_cons.mp hl
    rw [paired,List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,ih h.2⟩
    · simp only [List.mem_cons, not_or]
      refine ⟨by simp,?_⟩
      intro hx
      obtain ⟨x,hx,he⟩ := (inr_mem g (g a) l).1 hx
      exact h.1 ((hg he) ▸ hx)
    · intro hx
      exact h.1 ((inl_mem g a l).1 hx)

theorem full {A : Type} (g : A→A) (hg : Function.Surjective g) (l : List A)
    (hl : ∀ a,a∈l) : ∀ b,b∈paired g l := by
  intro b
  cases b with
  | inl a => exact (inl_mem g a l).2 (hl a)
  | inr b =>
    obtain ⟨a,ha⟩ := hg b
    exact (inr_mem g b l).2 ⟨a,hl a,ha⟩

theorem noAA {A : Type} (g : A→A) (a b : A) (l : List A) :
    (Sum.inl a,Sum.inl b) ∉ chain (paired g l) := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      simp only [paired,chain] at ih ⊢
      simpa using ih

theorem noBB {A : Type} (g : A→A) (a b : A) (l : List A) :
    (Sum.inr a,Sum.inr b) ∉ chain (paired g l) := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      simp only [paired,chain] at ih ⊢
      simpa using ih

theorem arcBA {A : Type} (g : A→A) (a b : A) (l : List A) :
    (Sum.inr b,Sum.inl a) ∈ chain (paired g l) ↔ a ∈ l ∧ g a=b := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil =>
      simp [paired,chain]
      constructor
      · intro ⟨h,e⟩; exact ⟨e,by rw [e,h]⟩
      · intro ⟨h,e⟩; exact ⟨by rw [← h,e],h⟩
    | cons y l =>
      have E : chain (paired g (x::y::l)) =
        (Sum.inr (g x),Sum.inl x) :: (Sum.inl x,Sum.inr (g y)) :: chain (paired g (y::l)) := rfl
      rw [E]
      simp only [List.mem_cons,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq,Sum.inr_ne_inl, false_and,
        false_or,ih]
      constructor
      · intro h
        rcases h with ⟨h,e⟩|⟨h,e⟩
        · exact ⟨Or.inl e,by rw [e,← h]⟩
        · exact ⟨Or.inr h,e⟩
      · intro ⟨h,e⟩
        rcases h with h|h
        · exact Or.inl ⟨by rw [←h,e],h⟩
        · exact Or.inr ⟨h,e⟩

theorem arcAB {A : Type} (g : A→A) (a b : A) (l : List A) :
    (Sum.inl a,Sum.inr b) ∈ chain (paired g l) ↔ ∃ c, (a,c)∈chain l ∧ g c=b := by
  induction l with
  | nil => simp [paired,chain]
  | cons x l ih =>
    cases l with
    | nil => simp [paired,chain]
    | cons y l =>
      have E : chain (paired g (x::y::l)) =
        (Sum.inr (g x),Sum.inl x) :: (Sum.inl x,Sum.inr (g y)) :: chain (paired g (y::l)) := rfl
      rw [E]
      simp only [List.mem_cons,Prod.mk.injEq,Sum.inl_ne_inr, false_and,false_or,
        Sum.inl.injEq,Sum.inr.injEq,chain,ih]
      constructor
      · intro h
        rcases h with ⟨h,e⟩|⟨c,h,e⟩
        · exact ⟨y,Or.inl ⟨h,rfl⟩,e.symm⟩
        · exact ⟨c,Or.inr h,e⟩
      · intro ⟨c,h,e⟩
        rcases h with ⟨h,j⟩|h
        · subst c
          exact Or.inl ⟨h,e.symm⟩
        · exact Or.inr ⟨c,h,e⟩

end PairedRows
