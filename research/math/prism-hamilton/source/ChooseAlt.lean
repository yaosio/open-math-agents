import ThreeSwitch
import Glue

namespace PrismChooseAlt
open SimpleGraph ThreeSwitch

def tail : Fin 6 ↪ Fin 8 := ⟨fun x => ⟨x.val + 2, by omega⟩,
  fun x y h => Fin.ext (by have h' := congrArg Fin.val h; simp at h'; omega)⟩

def old : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 3 ⊔ edge 4 5 ⊔ edge 6 7
def alt1 : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 4 ⊔ edge 3 7 ⊔ edge 5 6
def alt2 : SimpleGraph (Fin 8) := edge 0 1 ⊔ edge 2 6 ⊔ edge 3 5 ⊔ edge 4 7

lemma map_sup_graph {U W : Type*} (i : U ↪ W) (G H : SimpleGraph U) :
    (G ⊔ H).map i = G.map i ⊔ H.map i := by
  ext u v; simp only [map_adj, sup_adj]; aesop

lemma map_edge_graph {U W : Type*} (i : U ↪ W) (a b : U) :
    (edge a b).map i = edge (i a) (i b) := by
  ext u v; simp only [map_adj,edge_adj]
  constructor
  · rintro ⟨x,y,⟨h,hne⟩,rfl,rfl⟩
    exact ⟨h.elim (fun ⟨e,f⟩ => Or.inl ⟨congrArg i e,congrArg i f⟩)
      (fun ⟨e,f⟩ => Or.inr ⟨congrArg i e,congrArg i f⟩),i.injective.ne hne⟩
  · rintro ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,h⟩
    · exact ⟨a,b,⟨Or.inl ⟨rfl,rfl⟩,fun e => h (congrArg i e)⟩,rfl,rfl⟩
    · exact ⟨b,a,⟨Or.inr ⟨rfl,rfl⟩,fun e => h (congrArg i e)⟩,rfl,rfl⟩

lemma old_map {W : Type*} (i : Fin 8 ↪ W) :
    old.map i = edge (i 0) (i 1) ⊔ P0 (tail.trans i) := by
  simp [old, P0, map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl
lemma alt1_map {W : Type*} (i : Fin 8 ↪ W) :
    alt1.map i = edge (i 0) (i 1) ⊔ P1 (tail.trans i) := by
  simp [alt1, P1,map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl
lemma alt2_map {W : Type*} (i : Fin 8 ↪ W) :
    alt2.map i = edge (i 0) (i 1) ⊔ P2 (tail.trans i) := by
  simp [alt2, P2,map_sup_graph,map_edge_graph,tail,sup_assoc] <;> rfl

lemma p0_map {W : Type*} (p : Fin 6 ↪ W) :
    (P0 (Function.Embedding.refl (Fin 6))).map p = P0 p := by
  simp [P0,map_sup_graph,map_edge_graph]

lemma p0_deg_refl (v : Fin 6) :
    PrismGlue.deg (P0 (Function.Embedding.refl (Fin 6))) v = 1 := by
  have h : ∃ k : Fin 6, ∀ l, (P0 (Function.Embedding.refl (Fin 6))).Adj v l ↔ l = k := by
    fin_cases v
    · refine ⟨1, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨0, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨3, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨2, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨5, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
    · refine ⟨4, ?_⟩; intro l; fin_cases l <;> simp [P0, edge_adj, sup_adj]
  obtain ⟨k,hk⟩ := h
  unfold PrismGlue.deg
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨k,(hk k).mpr rfl⟩,
    fun w => Subtype.ext ((hk w.val).mp w.property)⟩

lemma deg_p0 {W : Type*} [DecidableEq W] (p : Fin 6 ↪ W) (w : W) :
    PrismGlue.deg (P0 p) w = if (∃ i, p i = w) then 1 else 0 := by
  rw [← p0_map p]
  split
  · rename_i h
    obtain ⟨i,rfl⟩ := h
    rw [PrismGlue.deg_map,p0_deg_refl]
  · exact PrismGlue.deg_map_out _ _ _ ‹_›

lemma disj_front_tail {W : Type*} (i : Fin 8 ↪ W) (u v : W) :
    ¬ ((edge (i 0) (i 1)).Adj u v ∧ (P0 (tail.trans i)).Adj u v) := by
  simp only [edge_adj,P0,sup_adj,tail,Function.Embedding.trans_apply]
  rintro ⟨⟨h|h,_⟩,k⟩ <;> rcases h with ⟨rfl,rfl⟩ <;>
    rcases k with (k|k)|k <;> rcases k.1 with h|h <;>
    have hh := i.injective h.1 <;> exact (by decide : ¬ _ = _) hh

lemma deg_eq {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) :
    PrismGlue.deg H v = H.degree v := by
  unfold PrismGlue.deg
  rw [Nat.card_eq_fintype_card]
  exact H.card_neighborSet_eq_degree v

theorem choose {W : Type*} [Fintype W] (i : Fin 8 ↪ W) (A : SimpleGraph W)
    (hconn : (A ⊔ old.map i).Connected)
    (hdeg : ∀ v, PrismGlue.deg (A ⊔ old.map i) v = 2)
    (hdisj : ∀ u v, ¬ (A.Adj u v ∧ (old.map i).Adj u v)) :
    (A ⊔ alt1.map i).Connected ∨ (A ⊔ alt2.map i).Connected := by
  classical
  let H := A ⊔ edge (i 0) (i 1)
  let p := tail.trans i
  have hg : A ⊔ old.map i = H ⊔ P0 p := by rw [old_map]; simp [H,p,sup_assoc]
  have hd : ∀ u v, ¬ (H.Adj u v ∧ (P0 p).Adj u v) := by
    rintro u v ⟨ha|ha,hp⟩
    · exact hdisj u v ⟨ha,by rw [old_map]; exact Or.inr hp⟩
    · exact disj_front_tail i u v ⟨ha,hp⟩
  have hodd : ∀ v, Odd (H.degree v) ↔ ∃ j, p j = v := by
    intro v
    have hv := hdeg v
    rw [hg,PrismGlue.deg_sup _ _ _ (hd v),deg_p0,deg_eq] at hv
    split at hv
    · rename_i h
      have hh : H.degree v = 1 := by omega
      simp [hh,h]
    · rename_i h
      have hh : H.degree v = 2 := by omega
      simp [hh,h]
  have hc : (H ⊔ P0 p).Preconnected := hg ▸ hconn.preconnected
  haveI : Nonempty W := hconn.nonempty
  rcases three_switch H p hodd hc with h|h
  · left; rw [alt1_map,←sup_assoc]; exact ⟨h⟩
  · right; rw [alt2_map,←sup_assoc]; exact ⟨h⟩

#print axioms choose
end PrismChooseAlt
