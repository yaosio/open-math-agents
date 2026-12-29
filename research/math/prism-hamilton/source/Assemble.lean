import Glue
import ChooseAlt
import LocalCheck

namespace PrismAssemble
open SimpleGraph PrismGlue PrismLocal

/-- The new local piece has the same degrees, and may replace a vertex-inside path cover. -/
theorem glue_one {V W : Type*} [Finite V] [Finite W]
    (A : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (idx : Idx) (red : Bool)
    (hreg : ∀ v, deg (A ⊔ (orig idx red).map i) v = 2)
    (hconn : (A ⊔ (short idx red).map i).Connected)
    (hdisj₀ : ∀ u v, ¬ (A.Adj u v ∧ ((orig idx red).map i).Adj u v))
    (hdisj₁ : ∀ u v, ¬ ((A.map j).Adj u v ∧ ((long idx red).map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    (A.map j ⊔ (long idx red).map k).Connected ∧
    (∀ w, deg (A.map j ⊔ (long idx red).map k) w = 2) := by
  constructor
  · refine connected_replace A (short idx red) (long idx red) i j k (g idx red) hconn ?_
      (local_reachable idx red) (local_cover idx red) (fun x => ⟨t x,hident x⟩) hcover
    intro x y h
    have hd : deg (A ⊔ (orig idx red).map i) (i x) = 2 := hreg (i x)
    rw [deg_sup _ _ _ (hdisj₀ (i x)),deg_map,deg_orig_short] at hd
    letI : Nonempty {u // A.Adj (i x) u} := ⟨⟨y,h⟩⟩
    have hp : 0 < deg A (i x) := Nat.card_pos
    rw [local_fix_deg idx red x (by omega),hident]
  · exact regular_replace A (orig idx red) (long idx red) i j k t hreg hdisj₀ hdisj₁ hident hinter
      (long_degree idx red) (long_new_degree idx red) hcover

/-- Split a graph into exterior edges and a prescribed finite restriction. -/
theorem split_graph {V I : Type*} (H : SimpleGraph V) (L F : SimpleGraph I) (i : I ↪ V)
    (hf : ∀ x y, F.Adj x y ↔ L.Adj x y ∧ H.Adj (i x) (i y)) :
    H = (H \ L.map i) ⊔ F.map i := by
  ext u v
  constructor
  · intro h
    by_cases hl : (L.map i).Adj u v
    · right
      obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i L u v).1 hl
      exact (SimpleGraph.map_adj i F (i x) (i y)).2 ⟨x,y,(hf x y).2 ⟨hxy,h⟩,rfl,rfl⟩
    · exact Or.inl ⟨h,hl⟩
  · rintro (⟨h,_⟩ | h)
    · exact h
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i F u v).1 h
      exact ((hf x y).1 hxy).2

/-- Two imported color factors glue to disjoint new factors of the expanded graph. -/
theorem glue_factors {V W : Type*} [Finite V] [Finite W]
    (A B : SimpleGraph V) (i : Fin 8 ↪ V) (j : V ↪ W) (k : Fin 16 ↪ W)
    (idx : Idx)
    (hregA : ∀ v, deg (A ⊔ (orig idx true).map i) v = 2)
    (hregB : ∀ v, deg (B ⊔ (orig idx false).map i) v = 2)
    (hconnA : (A ⊔ (short idx true).map i).Connected)
    (hconnB : (B ⊔ (short idx false).map i).Connected)
    (hdisjA : ∀ u v, ¬ (A.Adj u v ∧ ((orig idx true).map i).Adj u v))
    (hdisjB : ∀ u v, ¬ (B.Adj u v ∧ ((orig idx false).map i).Adj u v))
    (hAB : ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v))
    (hsep : ∀ u v, ¬ (((A ⊔ B).map j).Adj u v ∧ (longBase.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∃ P Q : SimpleGraph W, P.Connected ∧ Q.Connected ∧ (∀ w, deg P w = 2) ∧
      (∀ w, deg Q w = 2) ∧ (∀ u v, ¬ (P.Adj u v ∧ Q.Adj u v)) ∧
      P ⊔ Q = (A ⊔ B).map j ⊔ longBase.map k := by
  have hsub (red : Bool) : long idx red ≤ longBase := by
    intro u v h
    apply (long_base idx u v).2
    cases red <;> simp_all
  have hdisjA' (u v : W) : ¬ ((A.map j).Adj u v ∧ ((long idx true).map k).Adj u v) := by
    rintro ⟨h1,h2⟩
    exact hsep u v ⟨(SimpleGraph.map_monotone j le_sup_left) h1,(SimpleGraph.map_monotone k (hsub true)) h2⟩
  have hdisjB' (u v : W) : ¬ ((B.map j).Adj u v ∧ ((long idx false).map k).Adj u v) := by
    rintro ⟨h1,h2⟩
    exact hsep u v ⟨(SimpleGraph.map_monotone j le_sup_right) h1,(SimpleGraph.map_monotone k (hsub false)) h2⟩
  obtain ⟨cA,dA⟩ := glue_one A i j k idx true hregA hconnA hdisjA hdisjA' hident hinter hcover
  obtain ⟨cB,dB⟩ := glue_one B i j k idx false hregB hconnB hdisjB hdisjB' hident hinter hcover
  refine ⟨_,_,cA,cB,dA,dB,?_,?_⟩
  · intro u v h
    rcases h with ⟨(a|a),(b|b)⟩
    · obtain ⟨a1,a2,ha,rfl,rfl⟩ := (SimpleGraph.map_adj j A u v).1 a
      obtain ⟨b1,b2,hb,hb1,hb2⟩ := (SimpleGraph.map_adj j B (j a1) (j a2)).1 b
      have h1 : b1 = a1 := j.injective hb1
      have h2 : b2 = a2 := j.injective hb2
      subst b1; subst b2
      exact hAB _ _ ⟨ha,hb⟩
    · exact hsep _ _ ⟨(SimpleGraph.map_monotone j le_sup_left) a,(SimpleGraph.map_monotone k (hsub false)) b⟩
    · exact hsep _ _ ⟨(SimpleGraph.map_monotone j le_sup_right) b,(SimpleGraph.map_monotone k (hsub true)) a⟩
    · obtain ⟨a1,a2,ha,rfl,rfl⟩ := (SimpleGraph.map_adj k (long idx true) u v).1 a
      have hb : (long idx false).Adj a1 a2 := (SimpleGraph.map_adj_apply).1 b
      exact long_disj idx _ _ ⟨ha,hb⟩
  · have hl : long idx true ⊔ long idx false = longBase := by ext u v; exact (long_base idx u v).symm
    rw [PrismChooseAlt.map_sup_graph, ← hl, PrismChooseAlt.map_sup_graph]
    ac_rfl

end PrismAssemble
