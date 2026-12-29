import CycleHelpers
import Interface
import FactorCore

open SimpleGraph PrismGlue PrismLocal PrismCore PrismInterface PrismCycle
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

namespace PrismRoot

lemma deg_eq_degree {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) : deg G v = G.degree v := by
  unfold deg SimpleGraph.degree
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  congr 1
  ext u
  simp

lemma mono_subset {n : ℕ} (G₀ : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n)
    (h11 : u₁ ≠ v₁) (h22 : u₂ ≠ v₂) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    {x : Fin n × Fin 2} (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (h : s((u₁,0),(v₁,0)) ∈ a.edges ∧ s((u₁,1),(v₁,1)) ∈ a.edges ∧
      s((u₂,0),(v₂,0)) ∈ a.edges ∧ s((u₂,1),(v₂,1)) ∈ a.edges) :
    match0.map (oldPort u₁ v₁ u₂ v₂ h11 h22 h12 h13 h21 h23) ≤ walkGraph a := by
  intro p q hpq
  obtain ⟨x,y,hxy,rfl,rfl⟩ := (SimpleGraph.map_adj _ _ p q).1 hpq
  rcases (match_cases x y).1 hxy with hn | hn | hn | hn | hn | hn | hn | hn <;>
    rcases hn with ⟨rfl,rfl⟩ <;> simp [walkGraph,oldPort,ports,Sym2.eq_swap] at h ⊢ <;> tauto

theorem monochrome_expansion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (G₀ : SimpleGraph (Fin n)) (hc₀ : 3 < n) (hcardV : 12 ≤ Fintype.card V)
    (u₁ v₁ u₂ v₂ : Fin n) (e : (Fin n ⊕ Fin 4) ≃ V)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h23 : v₁ ≠ v₂)
    (he₁ : G₀.Adj u₁ v₁) (he₂ : G₀.Adj u₂ v₂)
    (hadj : ∀ a b, G.Adj (e a) (e b) ↔ ExpAdj G₀ u₁ v₁ u₂ v₂ a b)
    (x y : Fin n × Fin 2) (a : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk x x)
    (b : (G₀ □ (⊤ : SimpleGraph (Fin 2))).Walk y y)
    (ha : a.IsHamiltonianCycle) (hb : b.IsHamiltonianCycle)
    (hab : ∀ ed ∈ (G₀ □ (⊤ : SimpleGraph (Fin 2))).edgeSet, ed ∈ a.edges ↔ ed ∉ b.edges)
    (hmono : (s((u₁,0),(v₁,0)) ∈ a.edges ∧ s((u₁,1),(v₁,1)) ∈ a.edges ∧
      s((u₂,0),(v₂,0)) ∈ a.edges ∧ s((u₂,1),(v₂,1)) ∈ a.edges) ∨
      (s((u₁,0),(v₁,0)) ∈ b.edges ∧ s((u₁,1),(v₁,1)) ∈ b.edges ∧
      s((u₂,0),(v₂,0)) ∈ b.edges ∧ s((u₂,1),(v₂,1)) ∈ b.edges)) :
    HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let P := G₀ □ (⊤ : SimpleGraph (Fin 2))
  let Q := G □ (⊤ : SimpleGraph (Fin 2))
  let i := oldPort u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23
  let j := oldEmb e
  let k := localEmb e i
  let H := walkGraph a
  let K := walkGraph b
  have hcard : 3 ≤ Fintype.card (Fin n × Fin 2) := by simp; omega
  have hcard' : 4 < Fintype.card (Fin n × Fin 2) := by simp; omega
  have hregH : ∀ v, deg H v = 2 := fun v => by rw [deg_eq_degree]; exact walkGraph_regular_of_ham a hcard ha v
  have hregK : ∀ v, deg K v = 2 := fun v => by rw [deg_eq_degree]; exact walkGraph_regular_of_ham b hcard hb v
  have hconnH : H.Connected := walkGraph_connected_of_ham a ha
  have hconnK : K.Connected := walkGraph_connected_of_ham b hb
  have hleH : H ≤ P := fun u v h => a.adj_of_mem_edges h
  have hleK : K ≤ P := fun u v h => b.adj_of_mem_edges h
  have hdisj : ∀ u v, ¬ (H.Adj u v ∧ K.Adj u v) := fun u v ⟨h1,h2⟩ => ((hab s(u,v) (a.edges_subset_edgeSet h1)).mp h1) h2
  have hcov : ∀ u v, P.Adj u v → H.Adj u v ∨ K.Adj u v := by
    intro u v h; by_cases h1 : s(u,v) ∈ a.edges
    · exact Or.inl h1
    · right; by_contra h2; exact h1 ((hab s(u,v) h).mpr h2)
  have hHK : H ⊔ K = P := by
    ext u v; exact ⟨fun h => h.elim (fun h => hleH h) (fun h => hleK h),hcov u v⟩
  have hlocal : oldBase.map i ≤ P := local_le_prism G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 he₁ he₂
  have hsep := exterior_separate G₀ u₁ v₁ u₂ v₂ e he₁.ne he₂.ne h12 h13 h21 h23
  have hEq : (P \ oldBase.map i).map j ⊔ longBase.map k = Q :=
    new_graph_eq G₀ G u₁ v₁ u₂ v₂ e he₁.ne he₂.ne h12 h13 h21 h23 hadj hlocal
  have hident : ∀ (z : Fin 8), k (t z) = j (i z) := local_old e i
  have hinter : ∀ v z, j v = k z → ∃ w, i w = v := by
    intro v z hz
    obtain ⟨w,hw,hwi⟩ := (local_old_iff e i z v).1 hz.symm
    exact ⟨w,hwi⟩
  have hcover : ∀ w, (∃ v, j v = w) ∨ (∃ z, k z = w) := by
    intro w
    rcases cover_emb e w with h | ⟨z,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨Fin.natAdd 8 z,(local_new e i z).trans h⟩
  have finish (R B : SimpleGraph (Fin n × Fin 2))
      (hr : ∀ v, deg R v = 2) (hb : ∀ v, deg B v = 2)
      (cr : R.Connected) (cb : B.Connected) (hRB : R ⊔ B = P)
      (hd : ∀ u v, ¬(R.Adj u v ∧ B.Adj u v)) (hm : match0.map i ≤ R) : HasHamiltonDecomposition Q := by
    obtain ⟨R',B',cr',cb',dr,db,hd',heq⟩ := mono_square_factors P R B i j k hcard' hr hb cr cb hRB hd hlocal hm hsep hident hinter hcover
    have hu : R' ⊔ B' = Q := heq.trans hEq
    letI : DecidableRel R'.Adj := Classical.decRel _
    letI : DecidableRel B'.Adj := Classical.decRel _
    have rr : R'.IsRegularOfDegree 2 := fun w => by rw [← deg_eq_degree]; exact dr w
    have rb : B'.IsRegularOfDegree 2 := fun w => by rw [← deg_eq_degree]; exact db w
    have hcardQ : 3 ≤ Fintype.card (V × Fin 2) := by simp; omega
    exact hasHamiltonDecomposition_of_two_factors Q R' B' hcardQ
      (by rw [← hu]; exact le_sup_left) (by rw [← hu]; exact le_sup_right) hd'
      (fun u v h => by rwa [← hu] at h) rr rb cr' cb'
  rcases hmono with ha'|hb'
  · exact finish H K hregH hregK hconnH hconnK hHK hdisj (mono_subset G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 a ha')
  · exact finish K H hregK hregH hconnK hconnH ((sup_comm K H).trans hHK) (fun u v h => hdisj u v h.symm) (mono_subset G₀ u₁ v₁ u₂ v₂ he₁.ne he₂.ne h12 h13 h21 h23 b hb')

end PrismRoot

theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1_H1_R2_H1_R1.H2 := by
  intro V instF instD G instAdj hc hr hp hb hcard n G₀ instAdj₀ u₁ v₁ u₂ v₂ e hc₀ hr₀ hp₀ hb₀ h12 h13 h21 h23 he₁ he₂ hadj hex
  have hn : 3 < n := by simpa using hc₀.1
  obtain ⟨x,y,a,b,ha,hb,hab,hmono⟩ := hex
  exact PrismRoot.monochrome_expansion G G₀ hn hcard u₁ v₁ u₂ v₂ e h12 h13 h21 h23 he₁ he₂ hadj x y a b ha hb hab hmono

#print axioms OMA.solution
