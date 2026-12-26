import LatinProlong
import CycleSplice

namespace PathDouble
open LatinProlong CycleSplice

def Unique {A : Type} (p : A → Prop) : Prop := ∃ a, p a ∧ ∀ b, p b → b=a

structure System (A : Type) where
  row : A → List A
  finish : A → A
  start_eq : ∀ a, (row a).head? = some a
  finish_eq : ∀ a, (row a).getLast? = some (finish a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b ∈ row a
  finish_bij : Bij finish
  cover : ∀ a b, a ≠ b → Unique (fun i => (a,b) ∈ chain (row i))

structure AlternatingRows (A : Type) where
  row : A → List (Sum A A)
  start_eq : ∀ a, (row a).head? = some (.inr a)
  finish_eq : ∀ a, (row a).getLast? = some (.inl a)
  nodup : ∀ a, (row a).Nodup
  full : ∀ a b, b ∈ row a
  noAA : ∀ a b i, (Sum.inl a,Sum.inl b) ∉ chain (row i)
  noBB : ∀ a b i, (Sum.inr a,Sum.inr b) ∉ chain (row i)
  noMatch : ∀ a i, (Sum.inl a,Sum.inr a) ∉ chain (row i)
  coverAB : ∀ a b, a ≠ b → Unique (fun i => (Sum.inl a,Sum.inr b) ∈ chain (row i))
  coverBA : ∀ a b, Unique (fun i => (Sum.inr a,Sum.inl b) ∈ chain (row i))

theorem rowNonempty {A : Type} (P : System A) (a : A) : P.row a ≠ [] := by
  intro h
  have hs := P.start_eq a
  rw [h] at hs
  simp at hs

theorem chain_map {A B : Type} (f : A→B) (l : List A) :
    chain (l.map f) = (chain l).map (fun p => (f p.1,f p.2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons,chain]
      apply congrArg (List.cons (f a,f b))
      simpa only [List.map_cons] using ih

def heavy {A : Type} (P Q : System A) (a : A) : List (Sum A A) :=
  (P.row a).map Sum.inl ++ (Q.row (P.finish a)).map Sum.inr

theorem heavy_start {A : Type} (P Q : System A) (a : A) :
    (heavy P Q a).head? = some (Sum.inl a) := by
  simp [heavy,List.head?_append,List.head?_map,P.start_eq]

theorem heavy_finish {A : Type} (P Q : System A) (a : A) :
    (heavy P Q a).getLast? = some (Sum.inr (Q.finish (P.finish a))) := by
  simp [heavy,List.getLast?_append,List.getLast?_map,Q.finish_eq]

theorem heavy_nodup {A : Type} (P Q : System A) (a : A) : (heavy P Q a).Nodup := by
  unfold heavy
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · exact List.Pairwise.map Sum.inl (fun a b h e=>h (Sum.inl.inj e)) (P.nodup a)
  · exact List.Pairwise.map Sum.inr (fun a b h e=>h (Sum.inr.inj e)) (Q.nodup (P.finish a))
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem heavy_full {A : Type} (P Q : System A) (a : A) (b : Sum A A) :
    b ∈ heavy P Q a := by
  unfold heavy
  apply List.mem_append.mpr
  cases b with
  | inl b => exact Or.inl (List.mem_map.mpr ⟨b,P.full a b,rfl⟩)
  | inr b => exact Or.inr (List.mem_map.mpr ⟨b,Q.full (P.finish a) b,rfl⟩)

theorem heavy_arcs {A : Type} (P Q : System A) (a : A) :
    chain (heavy P Q a) =
      (chain (P.row a)).map (fun p => (Sum.inl p.1,Sum.inl p.2)) ++
      [(Sum.inl (P.finish a),Sum.inr (P.finish a))] ++
      (chain (Q.row (P.finish a))).map (fun p => (Sum.inr p.1,Sum.inr p.2)) := by
  unfold heavy
  have hp : (P.row a).map (Sum.inl : A→Sum A A) ≠ [] := by
    intro h
    have he := P.start_eq a
    have hm := congrArg List.head? h
    rw [List.head?_map,he] at hm
    simp at hm
  have hq : (Q.row (P.finish a)).map (Sum.inr : A→Sum A A) ≠ [] := by
    intro h
    have he := Q.start_eq (P.finish a)
    have hm := congrArg List.head? h
    rw [List.head?_map,he] at hm
    simp at hm
  rw [chain_append _ _ hp hq,chain_map,chain_map]
  have H : ((P.row a).map (Sum.inl : A→Sum A A)).getLast hp = Sum.inl (P.finish a) := by
    have he := P.finish_eq a
    have hm := List.getLast?_eq_some_getLast hp
    rw [List.getLast?_map,he] at hm
    exact (Option.some.inj hm).symm
  have J : ((Q.row (P.finish a)).map (Sum.inr : A→Sum A A)).head hq = Sum.inr (P.finish a) := by
    have he := Q.start_eq (P.finish a)
    have hm := List.head?_eq_some_head hq
    rw [List.head?_map,he] at hm
    exact (Option.some.inj hm).symm
  rw [H,J]

theorem heavyAA {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inl a,Sum.inl b) ∈ chain (heavy P Q i) ↔ (a,b) ∈ chain (P.row i) := by
  rw [heavy_arcs]
  simp [List.mem_map]

theorem heavyBB {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inr a,Sum.inr b) ∈ chain (heavy P Q i) ↔ (a,b) ∈ chain (Q.row (P.finish i)) := by
  rw [heavy_arcs]
  simp [List.mem_map]

theorem heavyAB {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inl a,Sum.inr b) ∈ chain (heavy P Q i) ↔ P.finish i=a ∧ a=b := by
  rw [heavy_arcs]
  simp [List.mem_map]
  constructor
  · intro ⟨h,j⟩
    exact ⟨h.symm,h.trans j.symm⟩
  · intro ⟨h,j⟩
    exact ⟨h.symm,(h.trans j).symm⟩

theorem heavyBA {A : Type} (P Q : System A) (a b i : A) :
    (Sum.inr a,Sum.inl b) ∉ chain (heavy P Q i) := by
  rw [heavy_arcs]
  simp [List.mem_map]


theorem unique_left {A B : Type} (p : Sum A B → Prop) (q : A → Prop)
    (h : Unique q) (hL : ∀ a, p (.inl a) ↔ q a) (hR : ∀ b, ¬ p (.inr b)) :
    Unique p := by
  obtain ⟨a,ha,hu⟩ := h
  refine ⟨.inl a,(hL a).2 ha,?_⟩
  intro x hx
  cases x with
  | inl b => exact congrArg Sum.inl (hu b ((hL b).1 hx))
  | inr b => exact False.elim (hR b hx)

theorem unique_right {A B : Type} (p : Sum A B → Prop) (q : B → Prop)
    (h : Unique q) (hR : ∀ b, p (.inr b) ↔ q b) (hL : ∀ a, ¬ p (.inl a)) :
    Unique p := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨.inr b,(hR b).2 hb,?_⟩
  intro x hx
  cases x with
  | inl a => exact False.elim (hL a hx)
  | inr c => exact congrArg Sum.inr (hu c ((hR c).1 hx))

theorem unique_comp {A B : Type} (p : B → Prop) (f : A → B) (hp : Unique p) (hf : Bij f) :
    Unique (fun a=>p (f a)) := by
  obtain ⟨b,hb,hᵤ⟩ := hp
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,by change p (f a); rw [ha]; exact hb,fun x hx => hf.1 ((hᵤ (f x) hx).trans ha.symm)⟩

theorem unique_fiber {A B : Type} (f : A → B) (hf : Bij f) (b : B) :
    Unique (fun a=>f a=b) := by
  obtain ⟨a,ha⟩ := hf.2 b
  exact ⟨a,ha,fun x hx => hf.1 (hx.trans ha.symm)⟩

def doubleRow {A : Type} (P Q : System A) (R : AlternatingRows A) :
    Sum A A → List (Sum A A)
  | .inl a => heavy P Q a
  | .inr a => R.row a

def doubleEnd {A : Type} (P Q : System A) : Sum A A → Sum A A
  | .inl a => .inr (Q.finish (P.finish a))
  | .inr a => .inl a

theorem doubleEnd_bij {A : Type} (P Q : System A) : Bij (doubleEnd P Q) := by
  refine ⟨?_,?_⟩
  · intro a b h
    cases a <;> cases b <;> simp [doubleEnd] at h ⊢
    · exact P.finish_bij.1 (Q.finish_bij.1 h)
    · exact h
  · intro a
    cases a with
    | inl a => exact ⟨.inr a,rfl⟩
    | inr a =>
      obtain ⟨b,hb⟩ := Q.finish_bij.2 a
      obtain ⟨c,hc⟩ := P.finish_bij.2 b
      exact ⟨.inl c,by simp [doubleEnd,hc,hb]⟩

theorem double_cover {A : Type} (P Q : System A) (R : AlternatingRows A)
    (a b : Sum A A) (hne : a≠b) : Unique (fun i=>(a,b) ∈ chain (doubleRow P Q R i)) := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have neq : a≠b := fun h => hne (congrArg Sum.inl h)
      exact unique_left _ _ (P.cover a b neq) (heavyAA P Q a b) (R.noAA a b)
    | inr b =>
      by_cases he : a=b
      · subst b
        apply unique_left _ _ (unique_fiber P.finish P.finish_bij a)
        · intro i
          simpa [doubleRow] using heavyAB P Q a a i
        · exact R.noMatch a
      · apply unique_right _ _ (R.coverAB a b he)
        · intro i; rfl
        · intro i H
          exact he ((heavyAB P Q a b i).1 H).2
  | inr a =>
    cases b with
    | inl b =>
      exact unique_right _ _ (R.coverBA a b) (fun _=>Iff.rfl) (heavyBA P Q a b)
    | inr b =>
      have neq : a≠b := fun h => hne (congrArg Sum.inr h)
      exact unique_left _ _ (unique_comp _ P.finish (Q.cover a b neq) P.finish_bij)
        (heavyBB P Q a b) (R.noBB a b)

def double {A : Type} (P Q : System A) (R : AlternatingRows A) : System (Sum A A) where
  row := doubleRow P Q R
  finish := doubleEnd P Q
  start_eq := by
    intro a; cases a with
    | inl a => exact heavy_start P Q a
    | inr a => exact R.start_eq a
  finish_eq := by
    intro a; cases a with
    | inl a => exact heavy_finish P Q a
    | inr a => exact R.finish_eq a
  nodup := by
    intro a; cases a with
    | inl a => exact heavy_nodup P Q a
    | inr a => exact R.nodup a
  full := by
    intro a b; cases a with
    | inl a => exact heavy_full P Q a b
    | inr a => exact R.full a b
  finish_bij := doubleEnd_bij P Q
  cover := double_cover P Q R

end PathDouble

#print axioms PathDouble.double
#print axioms PathDouble.double_cover
