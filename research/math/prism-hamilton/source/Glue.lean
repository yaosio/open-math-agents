import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

namespace PrismGlue
open SimpleGraph

/-- Connectivity is preserved by a map that sends edges to paths and reaches every target vertex. -/
theorem connected_of_edge_paths {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hG : G.Connected)
    (hedge : ∀ u v, G.Adj u v → H.Reachable (f u) (f v))
    (hcover : ∀ w, ∃ v, H.Reachable w (f v)) : H.Connected := by
  have hm (u v : V) (p : G.Walk u v) : H.Reachable (f u) (f v) := by
    induction p with
    | nil => exact Reachable.refl _
    | cons h p ih => exact (hedge _ _ h).trans ih
  letI : Nonempty W := hG.nonempty.map f
  refine ⟨?_⟩
  intro a b
  obtain ⟨u, hu⟩ := hcover a
  obtain ⟨v, hv⟩ := hcover b
  obtain ⟨p⟩ := hG.preconnected u v
  exact hu.trans ((hm u v p).trans hv.symm)

/-- Gluing a finite local path cover to an exterior; the local map may move vertices
    invisible to the exterior. This statement is independent of graph cardinality. -/
theorem connected_replace {V W I J : Type*}
    (A : SimpleGraph V) (L₀ : SimpleGraph I) (L₁ : SimpleGraph J)
    (i : I ↪ V) (j : V ↪ W) (k : J ↪ W) (g : I → J)
    (hG : (A ⊔ L₀.map i).Connected)
    (hfix : ∀ x y, A.Adj (i x) y → k (g x) = j (i x))
    (hlocal : ∀ x y, L₀.Adj x y → L₁.Reachable (g x) (g y))
    (hcoverLocal : ∀ z, ∃ x, L₁.Reachable z (g x))
    (hi : ∀ x, ∃ z, k z = j (i x))
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    (A.map j ⊔ L₁.map k).Connected := by
  classical
  let f : V → W := fun v => if h : ∃ x, i x = v then k (g h.choose) else j v
  have hf (x : I) : f (i x) = k (g x) := by
    have h : ∃ y, i y = i x := ⟨x, rfl⟩
    simp only [f, dif_pos h]
    rw [i.injective h.choose_spec]
  have hfa (u v : V) (h : A.Adj u v) : f u = j u := by
    by_cases hu : ∃ x, i x = u
    · obtain ⟨x, rfl⟩ := hu
      rw [hf]
      exact hfix x v h
    · simp [f, hu]
  have hmapL (x y : J) (h : L₁.Reachable x y) :
      (A.map j ⊔ L₁.map k).Reachable (k x) (k y) := by
    let hK : L₁ →g L₁.map k := ⟨k, fun {a b} hab => (SimpleGraph.map_adj k L₁ (k a) (k b)).2 ⟨a,b,hab,rfl,rfl⟩⟩
    exact (h.map hK).mono le_sup_right
  refine connected_of_edge_paths (A ⊔ L₀.map i) (A.map j ⊔ L₁.map k) f hG ?_ ?_
  · intro u v huv
    rcases huv with ha | hl
    · rw [hfa u v ha, hfa v u ha.symm]
      exact (show (A.map j ⊔ L₁.map k).Adj (j u) (j v) from
        Or.inl ((SimpleGraph.map_adj j A (j u) (j v)).2 ⟨u,v,ha,rfl,rfl⟩)).reachable
    · obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj i L₀ u v).1 hl
      rw [hf,hf]
      exact hmapL _ _ (hlocal x y hxy)
  · intro w
    rcases hcover w with ⟨v,rfl⟩ | ⟨z,rfl⟩
    · by_cases hv : ∃ x, i x = v
      · obtain ⟨x,rfl⟩ := hv
        obtain ⟨z,hz⟩ := hi x
        obtain ⟨a,ha⟩ := hcoverLocal z
        refine ⟨i a, ?_⟩
        rw [hf, ← hz]
        exact hmapL _ _ ha
      · exact ⟨v, by rw [show f v = j v by simp [f,hv]]⟩
    · obtain ⟨a,ha⟩ := hcoverLocal z
      refine ⟨i a, ?_⟩
      rw [hf]
      exact hmapL _ _ ha

end PrismGlue

namespace PrismGlue
open SimpleGraph

/-- Degree without decidability parameters, for clean transport lemmas. -/
noncomputable def deg {V : Type*} (G : SimpleGraph V) (v : V) : ℕ := Nat.card {u // G.Adj v u}

theorem deg_map {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (v : V) :
    deg (G.map f) (f v) = deg G v := by
  unfold deg
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x => (⟨f x, (SimpleGraph.map_adj_apply).2 x.property⟩ : {u // (G.map f).Adj (f v) u})) ?_
  constructor
  · intro x y h
    exact Subtype.ext (f.injective (congrArg Subtype.val h))
  · rintro ⟨u,hu⟩
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f G (f v) u).1 hu
    have hav : a = v := f.injective ha
    subst a
    exact ⟨⟨b,hab⟩,Subtype.ext hb⟩

theorem deg_map_out {V W : Type*} (G : SimpleGraph V) (f : V ↪ W) (w : W)
    (h : ¬ ∃ v, f v = w) : deg (G.map f) w = 0 := by
  haveI : IsEmpty {u // (G.map f).Adj w u} := ⟨fun u => by
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f G w u).1 u.property
    exact h ⟨a,ha⟩⟩
  exact Nat.card_of_isEmpty

theorem deg_sup {V : Type*} [Finite V] (G H : SimpleGraph V) (v : V)
    (hdisj : ∀ u, ¬ (G.Adj v u ∧ H.Adj v u)) : deg (G ⊔ H) v = deg G v + deg H v := by
  unfold deg
  rw [← Nat.card_sum]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x : {u // G.Adj v u} ⊕ {u // H.Adj v u} =>
    match x with
    | Sum.inl u => (⟨u,Or.inl u.property⟩ : {u // (G ⊔ H).Adj v u})
    | Sum.inr u => ⟨u,Or.inr u.property⟩) ?_
  constructor
  · intro a b hab
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext (congrArg (fun x : {u // (G ⊔ H).Adj v u} => x.val) hab))
      | inr b => exact False.elim (hdisj a ⟨a.property, by have e : a.val = b.val := congrArg Subtype.val hab; exact e ▸ b.property⟩)
    | inr a => cases b with
      | inl b => exact False.elim (hdisj b ⟨b.property, by have e : a.val = b.val := congrArg Subtype.val hab; exact e ▸ a.property⟩)
      | inr b => exact congrArg Sum.inr (Subtype.ext (congrArg (fun x : {u // (G ⊔ H).Adj v u} => x.val) hab))
  · rintro ⟨u,hu⟩
    exact hu.elim (fun hg => ⟨Sum.inl ⟨u,hg⟩,rfl⟩) (fun hh => ⟨Sum.inr ⟨u,hh⟩,rfl⟩)

/-- Degree-two is preserved by a local replacement whose degree contributions agree at
    common vertices and equal two at the new vertices. -/
theorem regular_replace {V W I J : Type*} [Finite V] [Finite W] [Finite I] [Finite J]
    (A : SimpleGraph V) (L₀ : SimpleGraph I) (L₁ : SimpleGraph J)
    (i : I ↪ V) (j : V ↪ W) (k : J ↪ W) (t : I ↪ J)
    (hG : ∀ v, deg (A ⊔ L₀.map i) v = 2)
    (hdisj₀ : ∀ u v, ¬ (A.Adj u v ∧ (L₀.map i).Adj u v))
    (hdisj₁ : ∀ u v, ¬ ((A.map j).Adj u v ∧ (L₁.map k).Adj u v))
    (hident : ∀ x, k (t x) = j (i x))
    (hinter : ∀ v z, j v = k z → ∃ x, i x = v)
    (hdeg : ∀ x, deg L₁ (t x) = deg L₀ x)
    (hnew : ∀ z, (¬ ∃ x, t x = z) → deg L₁ z = 2)
    (hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w)) :
    ∀ w, deg (A.map j ⊔ L₁.map k) w = 2 := by
  intro w
  rw [deg_sup _ _ _ (hdisj₁ w)]
  by_cases hw : ∃ v, j v = w
  · obtain ⟨v,rfl⟩ := hw
    rw [deg_map]
    have hold := hG v
    rw [deg_sup _ _ _ (hdisj₀ v)] at hold
    by_cases hv : ∃ x, i x = v
    · obtain ⟨x,rfl⟩ := hv
      rw [← hident,deg_map,hdeg,← deg_map L₀ i x]
      exact hold
    · have hwk : ¬ ∃ z, k z = j v := by
        rintro ⟨z,hz⟩; exact hv (hinter v z hz.symm)
      rw [deg_map_out _ _ _ hwk]
      rw [deg_map_out _ _ _ hv] at hold
      exact hold
  · obtain ⟨z,rfl⟩ := (hcover w).resolve_left hw
    rw [deg_map_out _ _ _ hw,deg_map,zero_add]
    apply hnew
    rintro ⟨x,hx⟩
    exact hw ⟨i x, (hident x).symm.trans (congrArg k hx)⟩

end PrismGlue

namespace PrismGlue
open SimpleGraph

/-- If a spanning-degree graph embeds into a connected graph of the same degree,
    it must already span all vertices. -/
theorem surj_of_regular_embedding {V I : Type*} [Finite V] [Finite I] [Nonempty I]
    (H : SimpleGraph V) (L : SimpleGraph I) (f : I ↪ V) (d : ℕ)
    (hH : H.Connected) (hle : L.map f ≤ H)
    (hregH : ∀ v, deg H v = d) (hregL : ∀ x, deg L x = d) : Function.Surjective f := by
  classical
  let D := H \ L.map f
  have hs : H = L.map f ⊔ D := by
    ext u v
    change H.Adj u v ↔ (L.map f).Adj u v ∨ (H.Adj u v ∧ ¬ (L.map f).Adj u v)
    exact ⟨fun h => by by_cases hx : (L.map f).Adj u v <;> tauto,
      fun h => h.elim (fun h => hle h) And.left⟩
  have hd (x : I) : deg D (f x) = 0 := by
    have hr := hregH (f x)
    have hdj : ∀ u, ¬ ((L.map f).Adj (f x) u ∧ D.Adj (f x) u) := by
      intro u h; exact h.2.2 h.1
    rw [hs,deg_sup _ _ _ hdj,deg_map,hregL] at hr
    omega
  have hclosed (u v : V) (hu : ∃ x, f x = u) (h : H.Adj u v) : ∃ x, f x = v := by
    obtain ⟨x,rfl⟩ := hu
    have he : (L.map f).Adj (f x) v := by
      by_contra hh
      have hD : D.Adj (f x) v := ⟨h,hh⟩
      letI : Nonempty {u // D.Adj (f x) u} := ⟨⟨v,hD⟩⟩
      have hp : 0 < deg D (f x) := Nat.card_pos
      rw [hd x] at hp
      omega
    obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj f L (f x) v).1 he
    exact ⟨b,hb⟩
  have hwalk (u v : V) (p : H.Walk u v) (hu : ∃ x, f x = u) : ∃ x, f x = v := by
    induction p with
    | nil => exact hu
    | cons h p ih => exact ih (hclosed _ _ hu h)
  obtain ⟨x⟩ := ‹Nonempty I›
  intro v
  obtain ⟨p⟩ := hH (f x) v
  exact hwalk _ _ p ⟨x,rfl⟩

end PrismGlue
