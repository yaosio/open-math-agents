import Assemble
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace PrismCore
open SimpleGraph PrismGlue PrismLocal PrismAssemble

lemma map_adj_mono {V W : Type*} (i : V ↪ W) {G H : SimpleGraph V} (h : G ≤ H) : G.map i ≤ H.map i := SimpleGraph.map_monotone i h

def sq4 := EGraph ([(0,1),(2,3),(0,2),(1,3)] : List (Fin 4 × Fin 4))
instance : DecidableRel sq4.Adj := inferInstanceAs (DecidableRel (EGraph _).Adj)
lemma sq4_dc : ∀ x, dc sq4 x = 2 := by decide
lemma sq4_deg (x : Fin 4) : deg sq4 x = 2 := by rw [deg_dc,sq4_dc]

lemma no_red_square {V : Type*} [Fintype V] (H : SimpleGraph V) (f : Fin 4 ↪ V)
    (hcard : 4 < Fintype.card V) (hreg : ∀ v, deg H v = 2) (hconn : H.Connected)
    (h01 : H.Adj (f 0) (f 1)) (h23 : H.Adj (f 2) (f 3))
    (h02 : H.Adj (f 0) (f 2)) (h13 : H.Adj (f 1) (f 3)) : False := by
  have hle : sq4.map f ≤ H := by
    intro u v h
    obtain ⟨a,b,hab,rfl,rfl⟩ := (SimpleGraph.map_adj f sq4 u v).1 h
    have hc : ∀ a b : Fin 4, sq4.Adj a b →
        (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) ∨ (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨
        (a=0 ∧ b=2) ∨ (a=2 ∧ b=0) ∨ (a=1 ∧ b=3) ∨ (a=3 ∧ b=1) := by decide
    rcases hc a b hab with hxy | hxy | hxy | hxy | hxy | hxy | hxy | hxy <;>
      rcases hxy with ⟨rfl,rfl⟩ <;> first | exact h01 | exact h01.symm | exact h23 | exact h23.symm | exact h02 | exact h02.symm | exact h13 | exact h13.symm
  have hs := surj_of_regular_embedding H sq4 f 2 hconn hle hreg sq4_deg
  have hc := Fintype.card_le_of_surjective f hs
  simp at hc
  omega

def pickSquare (b : Bool) : Fin 4 ↪ Fin 8 :=
  ⟨fun x => ⟨x.val%2+4*(x.val/2)+(if b then 2 else 0),by cases b <;> simp <;> omega⟩,
   fun x y h => by cases b <;> apply Fin.ext <;> have hh := congrArg (fun z : Fin 8 => z.val) h <;> simp at hh <;> omega⟩

lemma no_pair {V : Type*} [Fintype V] (H : SimpleGraph V) (i : Fin 8 ↪ V)
    (hcard : 4 < Fintype.card V) (hreg : ∀ v, deg H v = 2) (hconn : H.Connected)
    (hm : match0.map i ≤ H) :
    (¬ (H.Adj (i (lo 0)) (i (hi 0)) ∧ H.Adj (i (lo 1)) (i (hi 1)))) ∧
    (¬ (H.Adj (i (lo 2)) (i (hi 2)) ∧ H.Adj (i (lo 3)) (i (hi 3)))) := by
  have hadj (x y : Fin 8) (h : match0.Adj x y) : H.Adj (i x) (i y) := hm ((SimpleGraph.map_adj_apply).2 h)
  constructor
  · rintro ⟨ha,hb⟩
    exact no_red_square H ((pickSquare false).trans i) hcard hreg hconn (hadj 0 1 (by decide))
      (hadj 4 5 (by decide)) ha hb
  · rintro ⟨ha,hb⟩
    exact no_red_square H ((pickSquare true).trans i) hcard hreg hconn (hadj 2 3 (by decide))
      (hadj 6 7 (by decide)) ha hb

lemma old_eq_match0 : orig 0 true = match0 := by ext x y; exact (by decide : ∀ u v : Fin 8, (orig 0 true).Adj u v ↔ match0.Adj u v) x y
local instance : DecidableRel PrismChooseAlt.alt1.Adj := by unfold PrismChooseAlt.alt1; infer_instance
local instance : DecidableRel PrismChooseAlt.alt2.Adj := by unfold PrismChooseAlt.alt2; infer_instance
local instance : DecidableRel PrismChooseAlt.old.Adj := by unfold PrismChooseAlt.old; infer_instance
lemma old_alt_eq0 : short 0 true = PrismChooseAlt.alt1 := by
  ext x y
  have h : ∀ u v : Fin 8, (short 0 true).Adj u v ↔ PrismChooseAlt.alt1.Adj u v := by simp only [PrismChooseAlt.alt1,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma old_alt_eq1 : short 1 true = PrismChooseAlt.alt2 := by
  ext x y
  have h : ∀ u v : Fin 8, (short 1 true).Adj u v ↔ PrismChooseAlt.alt2.Adj u v := by simp only [PrismChooseAlt.alt2,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma base_old_eq : match0 = PrismChooseAlt.old := by
  ext x y
  have h : ∀ u v : Fin 8, match0.Adj u v ↔ PrismChooseAlt.old.Adj u v := by simp only [PrismChooseAlt.old,SimpleGraph.sup_adj,SimpleGraph.edge_adj]; decide
  exact h x y
lemma orig0_1 (red : Bool) : orig 0 red = orig 1 red := by ext x y; exact (by decide : ∀ b : Bool, ∀ u v : Fin 8, (orig 0 b).Adj u v ↔ (orig 1 b).Adj u v) red x y

/-- General monochrome square patch, abstract graph interface. -/
theorem mono_square_factors {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (P : SimpleGraph V) (H K : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (hcard : 4 < Fintype.card V)
    (hHreg : ∀ v, deg H v = 2) (hKreg : ∀ v, deg K v = 2)
    (hHconn : H.Connected) (hKconn : K.Connected)
    (hHK : H ⊔ K = P) (hdisj : ∀ u v, ¬(H.Adj u v ∧ K.Adj u v))
    (hlocal : oldBase.map i ≤ P) (hmono : match0.map i ≤ H)
    (hsep : ∀ u v, ¬ (((P \ oldBase.map i).map j).Adj u v ∧ (longBase.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∃ R B : SimpleGraph W, R.Connected ∧ B.Connected ∧ (∀ w, deg R w = 2) ∧
      (∀ w, deg B w = 2) ∧ (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) ∧
      R ⊔ B = (P \ oldBase.map i).map j ⊔ longBase.map k := by
  classical
  let r : Fin 4 → Bool := fun x => decide (H.Adj (i (lo x)) (i (hi x)))
  have hn := no_pair H i hcard hHreg hHconn hmono
  have hn0 : ¬(r 0 = true ∧ r 1 = true) := by intro h; apply hn.1; exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  have hn1 : ¬(r 2 = true ∧ r 3 = true) := by intro h; apply hn.2; exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩
  obtain ⟨idx,hr,hidx⟩ := choose_idx r hn0 hn1
  let A := H \ oldBase.map i
  let B := K \ oldBase.map i
  have hext : A ⊔ B = P \ oldBase.map i := by
    ext u v
    change (H.Adj u v ∧ ¬(oldBase.map i).Adj u v) ∨ (K.Adj u v ∧ ¬(oldBase.map i).Adj u v) ↔ _
    rw [← hHK]
    change _ ↔ (H.Adj u v ∨ K.Adj u v) ∧ ¬ (oldBase.map i).Adj u v
    tauto
  have hred (x y : Fin 8) : (orig idx true).Adj x y ↔ oldBase.Adj x y ∧ H.Adj (i x) (i y) := by
    rw [orig_formula,old_formula]
    simp only [true_and]
    by_cases hm : match0.Adj x y
    · have hh : H.Adj (i x) (i y) := hmono (SimpleGraph.map_adj_apply.mpr hm)
      simp [hm,hh]
    · simp only [hm,false_or]
      constructor
      · rintro ⟨hu,hv⟩
        refine ⟨hu,?_⟩
        obtain ⟨z,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := rung_cases x y hu
        · have hz := hr z; have hh : (⟨(lo z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [lo]
          rw [hh,hz] at hv
          exact of_decide_eq_true hv
        · have hz := hr z; have hh : (⟨(hi z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [hi]
          rw [hh,hz] at hv
          exact (of_decide_eq_true hv).symm
      · rintro ⟨hu,hv⟩
        refine ⟨hu,?_⟩
        obtain ⟨z,(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := rung_cases x y hu
        · have hh : (⟨(lo z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [lo]
          rw [hh,hr]
          exact decide_eq_true hv
        · have hh : (⟨(hi z).val%4,by omega⟩ : Fin 4) = z := by apply Fin.ext; simp [hi]
          rw [hh,hr]
          exact decide_eq_true hv.symm
  have hblue (x y : Fin 8) : (orig idx false).Adj x y ↔ oldBase.Adj x y ∧ K.Adj (i x) (i y) := by
    constructor
    · intro hb
      have hl := (orig_base idx x y).2 (Or.inr hb)
      have hp : P.Adj (i x) (i y) := hlocal (SimpleGraph.map_adj_apply.mpr hl)
      rw [← hHK] at hp
      refine ⟨hl,hp.resolve_left (fun h => ?_)⟩
      exact orig_disj idx x y ⟨(hred x y).2 ⟨hl,h⟩,hb⟩
    · rintro ⟨hl,hk⟩
      exact ((orig_base idx x y).1 hl).resolve_left (fun h => hdisj _ _ ⟨(hred x y).1 h |>.2,hk⟩)
  have hsplitH : H = A ⊔ (orig idx true).map i := split_graph H oldBase _ i hred
  have hsplitK : K = B ⊔ (orig idx false).map i := split_graph K oldBase _ i hblue
  have finish (ix : Idx) (heqA : orig ix true = orig idx true) (heqB : orig ix false = orig idx false)
      (hcA : (A ⊔ (short ix true).map i).Connected)
      (hcB : (B ⊔ (short ix false).map i).Connected) :
      ∃ R B : SimpleGraph W, R.Connected ∧ B.Connected ∧ (∀ w, deg R w = 2) ∧
      (∀ w, deg B w = 2) ∧ (∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)) ∧
      R ⊔ B = (P \ oldBase.map i).map j ⊔ longBase.map k := by
    have hdisjA (u v : V) : ¬ (A.Adj u v ∧ ((orig ix true).map i).Adj u v) := by
      rintro ⟨ha,hb⟩; rw [heqA] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hred _ _).1 hxy).1)
    have hdisjB (u v : V) : ¬ (B.Adj u v ∧ ((orig ix false).map i).Adj u v) := by
      rintro ⟨ha,hb⟩; rw [heqB] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hblue _ _).1 hxy).1)
    obtain ⟨R,T,hR,hT,dr,dt,hd,he⟩ := glue_factors A B i j k ix
      (fun v => by rw [heqA,← hsplitH]; exact hHreg v)
      (fun v => by rw [heqB,← hsplitK]; exact hKreg v) hcA hcB hdisjA hdisjB
      (fun u v h => hdisj _ _ ⟨h.1.1,h.2.1⟩) (by rw [hext]; exact hsep) hident hinter hcover
    exact ⟨R,T,hR,hT,dr,dt,hd,he.trans (by rw [hext])⟩
  rcases idx_zero_or_large idx hidx with rfl | hlarge
  · have hbase : orig 0 true = PrismChooseAlt.old := old_eq_match0.trans base_old_eq
    rw [hbase] at hsplitH
    have hA : (A ⊔ PrismChooseAlt.old.map i).Connected := hsplitH ▸ hHconn
    have hdeg : ∀ v, deg (A ⊔ PrismChooseAlt.old.map i) v = 2 := fun v => hsplitH ▸ hHreg v
    have hdis (u v : V) : ¬ (A.Adj u v ∧ (PrismChooseAlt.old.map i).Adj u v) := by
      rintro ⟨ha,hb⟩
      rw [← hbase] at hb
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i _ u v).1 hb
      exact ha.2 (SimpleGraph.map_adj_apply.mpr ((hred _ _).1 hxy).1)
    rcases PrismChooseAlt.choose i A hA hdeg hdis with hA1 | hA2
    · apply finish 0 rfl rfl
      · rwa [old_alt_eq0]
      · rwa [← orig_blue_graph,← hsplitK]
    · apply finish 1 (orig0_1 true).symm (orig0_1 false).symm
      · rwa [old_alt_eq1]
      · rwa [← orig_blue_graph,← orig0_1,← hsplitK]
  · apply finish idx rfl rfl
    · rwa [← orig_red_graph idx hlarge,← hsplitH]
    · rwa [← orig_blue_graph,← hsplitK]

end PrismCore
