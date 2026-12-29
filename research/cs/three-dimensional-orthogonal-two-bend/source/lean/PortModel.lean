import LabelBlocks
import Wiring
import Mathlib.Tactic

namespace OrthPortModel
open OrthLabel OrthWiring PortFactors Equiv Finset
variable {n : Nat} {G : SimpleGraph (Fin n)}

def isTerminal (L : Model G) (v : Fin n) : Prop :=
  L.lab (L.blk v) ⟨v,rfl⟩ ∈ (L.kind (L.blk v)).terminals

abbrev Term (L : Model G) := {v : Fin n // isTerminal L v}
abbrev Six (L : Model G) := {b : Fin L.m // L.kind b = Kind.six}
abbrev Near (L : Model G) := {b : Fin L.m // L.kind b = Kind.missing}

noncomputable def sixIx : Fin 3 × Bool ≃ Fin 6 :=
  Fintype.equivFinOfCardEq (by simp)
noncomputable def nearIx : Bool ≃ {i : Fin 7 // i ∈ Kind.missing.terminals} where
  toFun t := ⟨if t then 4 else 3,by
    cases t
    · change (3 : Fin 7) ∈ ({3,4} : Finset (Fin 7))
      exact mem_insert_self _ _
    · change (4 : Fin 7) ∈ ({3,4} : Finset (Fin 7))
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr rfl))⟩
  invFun x := decide (x.val = 4)
  left_inv := by intro b; cases b <;> rfl
  right_inv := by
    intro ⟨i,hi⟩
    change i ∈ ({3,4} : Finset (Fin 7)) at hi
    have h : i = 3 ∨ i=4 := by simpa only [mem_insert,mem_singleton] using hi
    rcases h with rfl|rfl <;> rfl

noncomputable def labSix (L : Model G) (b : Six L) :
    {v : Fin n // L.blk v = b.val} ≃ Fin 6 :=
  (L.lab b).trans (finCongr (congrArg Kind.size b.property))
noncomputable def labNear (L : Model G) (b : Near L) :
    {v : Fin n // L.blk v = b.val} ≃ Fin 7 :=
  (L.lab b).trans (finCongr (congrArg Kind.size b.property))

lemma term_at (L : Model G) {v : Fin n} {b : Fin L.m} (h : L.blk v = b) :
    isTerminal L v ↔ L.lab b ⟨v,h⟩ ∈ (L.kind b).terminals := by subst b; rfl

lemma six_all (k : Kind) (h : k = Kind.six) (i : Fin k.size) : i ∈ k.terminals := by
  subst k
  exact mem_univ _
lemma seven_none (k : Kind) (h : k = Kind.seven) (i : Fin k.size) : i ∉ k.terminals := by
  subst k
  exact notMem_empty i
lemma near_mem (k : Kind) (h : k = Kind.missing) (i : Fin k.size) :
    i ∈ k.terminals ↔ finCongr (congrArg Kind.size h) i ∈ Kind.missing.terminals := by
  subst k
  rfl

lemma six_term (L : Model G) (b : Six L) (v : {v : Fin n // L.blk v = b.val}) :
    isTerminal L v.val := by
  rw [term_at L v.property]
  exact six_all _ b.property _

lemma near_term (L : Model G) (b : Near L) (v : {v : Fin n // L.blk v = b.val}) :
    isTerminal L v.val ↔ labNear L b v ∈ Kind.missing.terminals := by
  rw [term_at L v.property]
  exact near_mem _ b.property _
noncomputable def sixCount (L : Model G) := Fintype.card (Six L)
noncomputable def nearCount (L : Model G) := Fintype.card (Near L)
noncomputable def sixEq (L : Model G) : Six L ≃ Fin (sixCount L) := Fintype.equivFin _
noncomputable def nearEq (L : Model G) : Near L ≃ Fin (nearCount L) := Fintype.equivFin _

noncomputable def blockMap (L : Model G) : Fin (sixCount L) ⊕ Fin (nearCount L) → Fin L.m
  | .inl b => ((sixEq L).symm b).val
  | .inr b => ((nearEq L).symm b).val

lemma blockMap_inj (L : Model G) : Function.Injective (blockMap L) := by
  intro x y eq
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      congr 1
      exact (sixEq L).symm.injective (Subtype.ext eq)
    | inr b =>
      have ha := ((sixEq L).symm a).property
      have hb := ((nearEq L).symm b).property
      change ((sixEq L).symm a).val = ((nearEq L).symm b).val at eq
      rw [eq,hb] at ha
      contradiction
  | inr a =>
    cases y with
    | inl b =>
      have ha := ((nearEq L).symm a).property
      have hb := ((sixEq L).symm b).property
      change ((nearEq L).symm a).val = ((sixEq L).symm b).val at eq
      rw [eq,hb] at ha
      contradiction
    | inr b =>
      congr 1
      exact (nearEq L).symm.injective (Subtype.ext eq)

noncomputable def ver (L : Model G) : Ports (sixCount L) (nearCount L) → Term L
  | .inl x =>
      let b := (sixEq L).symm x.1
      let v := (labSix L b).symm (sixIx x.2)
      ⟨v.val,six_term L b v⟩
  | .inr x =>
      let b := (nearEq L).symm x.1
      let v := (labNear L b).symm (nearIx x.2).val
      ⟨v.val,(near_term L b v).mpr (by simp [v]; exact (nearIx x.2).property)⟩

lemma ver_block (L : Model G) (x : Ports (sixCount L) (nearCount L)) :
    L.blk (ver L x).val = blockMap L (block x) := by
  cases x with
  | inl a => exact ((labSix L ((sixEq L).symm a.1)).symm (sixIx a.2)).property
  | inr a => exact ((labNear L ((nearEq L).symm a.1)).symm (nearIx a.2).val).property

lemma six_var (L : Model G) (b : Six L) (i : Fin 6) :
    (ver L (.inl (sixEq L b,sixIx.symm i))).val = ((labSix L b).symm i).val := by
  change ((labSix L ((sixEq L).symm (sixEq L b))).symm (sixIx (sixIx.symm i))).val = _
  rw [(sixEq L).symm_apply_apply b,sixIx.apply_symm_apply i]
lemma near_var (L : Model G) (b : Near L) (i : {i : Fin 7 // i ∈ Kind.missing.terminals}) :
    (ver L (.inr (nearEq L b,nearIx.symm i))).val = ((labNear L b).symm i.val).val := by
  change ((labNear L ((nearEq L).symm (nearEq L b))).symm (nearIx (nearIx.symm i)).val).val = _
  rw [(nearEq L).symm_apply_apply b,nearIx.apply_symm_apply i]

lemma ver_inj (L : Model G) : Function.Injective (ver L) := by
  intro x y eq
  have beq : block x = block y := blockMap_inj L (by rw [← ver_block L x,← ver_block L y,eq])
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      have h : x.1 = y.1 := Sum.inl.inj beq
      rcases x with ⟨b,i⟩
      rcases y with ⟨b',j⟩
      change b=b' at h
      subst b'
      have q := congrArg Subtype.val eq
      change ((labSix L ((sixEq L).symm b)).symm (sixIx i)).val =
        ((labSix L ((sixEq L).symm b)).symm (sixIx j)).val at q
      have ee := sixIx.injective ((labSix L ((sixEq L).symm b)).symm.injective (Subtype.ext q))
      subst j
      rfl
    | inr y => contradiction
  | inr x =>
    cases y with
    | inl y => contradiction
    | inr y =>
      have h : x.1 = y.1 := Sum.inr.inj beq
      rcases x with ⟨b,i⟩
      rcases y with ⟨b',j⟩
      change b=b' at h
      subst b'
      have q := congrArg Subtype.val eq
      change ((labNear L ((nearEq L).symm b)).symm (nearIx i).val).val =
        ((labNear L ((nearEq L).symm b)).symm (nearIx j).val).val at q
      have ee := nearIx.injective (Subtype.ext ((labNear L ((nearEq L).symm b)).symm.injective (Subtype.ext q)))
      subst j
      rfl

lemma ver_surj (L : Model G) : Function.Surjective (ver L) := by
  intro v
  generalize h : L.kind (L.blk v.val) = k
  cases k
  · let b : Six L := ⟨L.blk v.val,h⟩
    let i := labSix L b ⟨v.val,rfl⟩
    refine ⟨.inl (sixEq L b,sixIx.symm i),Subtype.ext ?_⟩
    rw [six_var]
    simp [i]
  · exact False.elim (seven_none _ h _ ((term_at L rfl).mp v.property))
  · let b : Near L := ⟨L.blk v.val,h⟩
    let i : {i : Fin 7 // i ∈ Kind.missing.terminals} :=
      ⟨labNear L b ⟨v.val,rfl⟩,(near_term L b ⟨v.val,rfl⟩).mp v.property⟩
    refine ⟨.inr (nearEq L b,nearIx.symm i),Subtype.ext ?_⟩
    rw [near_var]
    simp [i]

noncomputable def portEq (L : Model G) : Ports (sixCount L) (nearCount L) ≃ Term L :=
  Equiv.ofBijective (ver L) ⟨ver_inj L,ver_surj L⟩

def externalAdj (L : Model G) (x y : Ports (sixCount L) (nearCount L)) : Prop :=
  G.Adj (ver L x).val (ver L y).val ∧ block x ≠ block y

lemma ext_unique (L : Model G) {x y z : Ports (sixCount L) (nearCount L)}
    (a : externalAdj L x y) (b : externalAdj L x z) : y = z := by
  apply ver_inj L
  apply Subtype.ext
  apply L.external_unique (ver L x).val
  · rw [ver_block,ver_block]
    exact fun h => a.2 (blockMap_inj L h)
  · rw [ver_block,ver_block]
    exact fun h => b.2 (blockMap_inj L h)
  · exact a.1
  · exact b.1

/-- A partial matching relation of maximum degree one is an involution
with fixed points exactly the vertices with no partner. -/
theorem make_matching {T : Type*} (R : T → T → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (unique : ∀ x y z, R x y → R x z → y=z) :
    ∃ M : Equiv.Perm T, Function.Involutive M ∧
    (∀ x y, R x y → M x = y) ∧ ∀ x, M x≠x → R x (M x) := by
  classical
  let f (x : T) := if h : ∃ y, R x y then h.choose else x
  have pair (x y : T) (h : R x y) : f x = y := by
    have e : ∃ y, R x y := ⟨y,h⟩
    simp only [f,dif_pos e]
    exact unique _ _ _ e.choose_spec h
  have rel (x : T) (h : f x ≠ x) : R x (f x) := by
    by_cases e : ∃ y, R x y
    · simp only [f,dif_pos e]
      exact e.choose_spec
    · exact False.elim (h (by simp [f,e]))
  have inv : Function.Involutive f := by
    intro x
    by_cases eq : f x = x
    · rw [eq,eq]
    · exact pair _ _ (sym _ _ (rel _ eq))
  exact ⟨⟨f,f,inv,inv⟩,inv,pair,rel⟩

theorem matching (L : Model G) : ∃ M : Equiv.Perm (Ports (sixCount L) (nearCount L)),
    Function.Involutive M ∧ (∀ x y, externalAdj L x y → M x = y) ∧
    ∀ x, M x ≠ x → block (M x) ≠ block x := by
  obtain ⟨M,inv,pair,rel⟩ := make_matching (externalAdj L)
    (fun x y h => ⟨h.1.symm,h.2.symm⟩) (fun x h => h.2 rfl) (fun _ _ _ => ext_unique L)
  exact ⟨M,inv,pair,fun x h => (rel x h).2.symm⟩

#print axioms portEq
#print axioms matching
end OrthPortModel
