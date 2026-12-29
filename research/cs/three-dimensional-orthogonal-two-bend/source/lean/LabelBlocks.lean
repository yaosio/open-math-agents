import CliqueBlocks
import K7Strong
import Mathlib.Tactic

namespace OrthLabel
open Finset SimpleGraph OrthClique
inductive Kind where
| six | seven | missing
 deriving DecidableEq

def Kind.size : Kind → Nat
| .six => 6
| _ => 7

def Kind.shape : (k : Kind) → SimpleGraph (Fin k.size)
| .six => ⊤
| .seven => ⊤
| .missing => K7Strong.missing

def Kind.terminals : (k : Kind) → Finset (Fin k.size)
| .six => univ
| .seven => ∅
| .missing => ({3,4} : Finset (Fin 7))

variable {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

structure Local (S : Finset (Fin n)) where
  kind : Kind
  lab : {v : Fin n // v ∈ S} ≃ Fin kind.size
  adj : ∀ u v : {v : Fin n // v ∈ S}, G.Adj u.val v.val ↔ kind.shape.Adj (lab u) (lab v)
  terminal : ∀ u : {v : Fin n // v ∈ S}, ∀ w, w ∉ S → G.Adj u.val w → lab u ∈ kind.terminals

lemma complete_no_external (degree : G.maxDegree ≤ 6) {S : Finset (Fin n)}
    (card : S.card = 7)
    (complete : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y)
    {v w : Fin n} (hv : v ∈ S) (hw : w ∉ S) (e : G.Adj v w) : False := by
  have hs : insert w (S.erase v) ⊆ G.neighborFinset v := by
    intro x hx
    rw [mem_neighborFinset]
    rcases mem_insert.mp hx with rfl|hx
    · exact e
    · exact complete v hv x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
  have hd := card_le_card hs
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (fun h => hw (mem_erase.mp h).2)] at hd
  have he := card_erase_add_one hv
  have hmax := G.degree_le_maxDegree v
  omega

lemma label_pair {α : Type} (e : α ≃ Fin 7) {a b : α} (ne : a ≠ b) :
    ∃ f : α ≃ Fin 7, f a = 3 ∧ f b = 4 := by
  let f := e.trans (Equiv.swap (e a) 3)
  have fa : f a = 3 := by simp [f]
  have fb : f b ≠ 3 := fun eq => ne (f.injective (fa.trans eq.symm))
  let g := f.trans (Equiv.swap (f b) 4)
  refine ⟨g, ?_, ?_⟩
  · change Equiv.swap (f b) 4 (f a) = 3
    rw [fa]
    exact Equiv.swap_apply_of_ne_of_ne fb.symm (by decide)
  · simp [g]

theorem label_local (degree : G.maxDegree ≤ 6) {S : Finset (Fin n)} (h : Block G S) :
    Nonempty (Local G S) := by
  classical
  rcases h with h|⟨C,D,c,d,ne,me,rfl⟩
  · let e : {v : Fin n // v ∈ S} ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa using h.1)
    refine ⟨⟨Kind.six,e,?_,?_⟩⟩
    · intro u v
      change G.Adj u.val v.val ↔ e u ≠ e v
      exact ⟨fun hx eq => hx.ne (congrArg Subtype.val (e.injective eq)),
        fun hx => h.2 _ u.property _ v.property (fun eq => hx (congrArg e (Subtype.ext eq)))⟩
    · simp [Kind.terminals]
  · obtain ⟨a,b,ab,ha,hb,hcard,adj,closed⟩ := seven_structure G degree c d ne me
    have am : a ∈ C ∪ D := by
      have h' : a ∈ C \ D := by rw [ha]; simp
      exact mem_union_left D (mem_sdiff.mp h').1
    have bm : b ∈ C ∪ D := by
      have h' : b ∈ D \ C := by rw [hb]; simp
      exact mem_union_right C (mem_sdiff.mp h').1
    let e : {v : Fin n // v ∈ C ∪ D} ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)
    by_cases edge : G.Adj a b
    · have complete : ∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, x ≠ y → G.Adj x y := by
        intro x hx y hy neq
        by_cases exc : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
        · rcases exc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact edge
          · exact edge.symm
        · exact adj x hx y hy neq exc
      refine ⟨⟨Kind.seven,e,?_,?_⟩⟩
      · intro u v
        change G.Adj u.val v.val ↔ e u ≠ e v
        exact ⟨fun hx eq => hx.ne (congrArg Subtype.val (e.injective eq)),
          fun hx => complete _ u.property _ v.property (fun eq => hx (congrArg e (Subtype.ext eq)))⟩
      · intro u w hw ex
        exact (complete_no_external G degree hcard complete u.property hw ex).elim
    · let a' : {v : Fin n // v ∈ C ∪ D} := ⟨a,am⟩
      let b' : {v : Fin n // v ∈ C ∪ D} := ⟨b,bm⟩
      obtain ⟨f,fa,fb⟩ := label_pair e (show a' ≠ b' from fun h => ab (congrArg Subtype.val h))
      have ia (u : {v : Fin n // v ∈ C ∪ D}) : f u = 3 ↔ u.val = a := by
        rw [← fa,f.injective.eq_iff]; exact Subtype.ext_iff
      have ib (u : {v : Fin n // v ∈ C ∪ D}) : f u = 4 ↔ u.val = b := by
        rw [← fb,f.injective.eq_iff]; exact Subtype.ext_iff
      refine ⟨⟨Kind.missing,f,?_,?_⟩⟩
      · intro u v
        change G.Adj u.val v.val ↔ f u ≠ f v ∧ ¬ ((f u = 3 ∧ f v = 4) ∨ (f u = 4 ∧ f v = 3))
        rw [ia,ib,ia,ib]
        constructor
        · intro ex
          refine ⟨fun h => ex.ne (congrArg Subtype.val (f.injective h)),?_⟩
          rintro (⟨hu,hv⟩|⟨hu,hv⟩)
          · exact edge (hu ▸ hv ▸ ex)
          · exact edge (hv ▸ hu ▸ ex.symm)
        · rintro ⟨h,exc⟩
          exact adj _ u.property _ v.property (fun eq => h (congrArg f (Subtype.ext eq))) exc
      · intro u w hw ex
        change f u ∈ ({3,4} : Finset (Fin 7))
        simp only [mem_insert,mem_singleton,ia,ib]
        by_contra h
        push_neg at h
        exact hw (closed _ u.property h.1 h.2 _ ex)

structure Model where
  m : Nat
  blk : Fin n → Fin m
  kind : Fin m → Kind
  lab : ∀ b, {v : Fin n // blk v = b} ≃ Fin (kind b).size
  adj : ∀ b (u v : {v : Fin n // blk v = b}),
    G.Adj u.val v.val ↔ (kind b).shape.Adj (lab b u) (lab b v)
  terminal : ∀ u v, blk u ≠ blk v → G.Adj u v →
    lab (blk u) ⟨u,rfl⟩ ∈ (kind (blk u)).terminals
  nonisolated : ∀ u, ∃ v, G.Adj u v ∧ blk u = blk v
  external_unique : ∀ u v w, blk u ≠ blk v → blk u ≠ blk w → G.Adj u v → G.Adj u w → v = w

theorem label_model (degree : G.maxDegree ≤ 6)
    (cover : ∀ v, ∃ C, Six G C ∧ v ∈ C) : Nonempty (Model G) := by
  classical
  obtain ⟨old,closed,mem⟩ := partition G degree cover
  let B := univ.image old
  let m := B.card
  let e : {S : Finset (Fin n) // S ∈ B} ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let blk (v : Fin n) := e ⟨old v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  let S (b : Fin m) : Finset (Fin n) := (e.symm b).val
  have eqb (v : Fin n) : S (blk v) = old v := by simp [S,blk]
  have memS (v : Fin n) (b : Fin m) : v ∈ S b ↔ blk v = b := by
    obtain ⟨w,hw,he⟩ := mem_image.mp (e.symm b).property
    have hb : blk w = b := by
      apply e.symm.injective
      rw [show e.symm (blk w) = ⟨old w,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩ by simp [blk]]
      exact Subtype.ext he
    rw [← hb,eqb,mem]
    exact ⟨fun eq => e.injective.eq_iff.mpr (Subtype.ext eq),fun eq => by simpa only [eqb] using congrArg S eq⟩
  have hblock (b : Fin m) : Block G (S b) := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp (e.symm b).property
    rw [← show old v = S b from eq]
    exact (closed v).1.1
  let L (b : Fin m) : Local G (S b) := Classical.choice (label_local G degree (hblock b))
  let E (b : Fin m) : {v : Fin n // blk v = b} ≃ {v : Fin n // v ∈ S b} :=
    Equiv.subtypeEquivRight (fun v => (memS v b).symm)
  let lab (b : Fin m) := (E b).trans (L b).lab
  refine ⟨⟨m,blk,fun b => (L b).kind,lab,?_,?_,?_,?_⟩⟩
  · intro b u v
    exact (L b).adj (E b u) (E b v)
  · intro u v ne ex
    exact (L (blk u)).terminal (E (blk u) ⟨u,rfl⟩) v
      (fun h => ne ((memS v (blk u)).mp h).symm) ex
  · intro u
    obtain ⟨C,hC,hu,hsub⟩ := block_cover G (hblock (blk u)) ((memS u (blk u)).mpr rfl)
    have hcard := hC.1
    have hc := card_erase_add_one hu
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (C.erase u).card by omega)
    exact ⟨v,hC.2 _ hu _ (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm,
      ((memS v (blk u)).mp (hsub (mem_erase.mp hv).2)).symm⟩
  · intro u v w hv hw ev ew
    exact OrthClique.external_unique G degree (hblock (blk u)) ((memS u (blk u)).mpr rfl)
      (fun h => hv ((memS v (blk u)).mp h).symm) (fun h => hw ((memS w (blk u)).mp h).symm) ev ew

#print axioms label_local
#print axioms label_model
end OrthLabel
