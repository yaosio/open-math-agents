import StatementMirror

namespace PrismCycle
open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
-- Credit: @justinehler (merged LTS reduction PR 376017, Part 1).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1.H1.R2.H1.R1.lean
private lemma card_filter_eq_of_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (i₁ i₂ : DecidablePred p) :
    (@Finset.filter _ p i₁ s).card = (@Finset.filter _ p i₂ s).card :=
  congrArg Finset.card (by ext x; simp)

private lemma ite_eq_of_dec {α : Type*} (p : Prop) (a b : α) (i₁ i₂ : Decidable p) :
    @ite α p i₁ a b = @ite α p i₂ a b := by
  by_cases h : p <;> simp [h]

-- ============================================================================
-- Part 1: Two-Factor <-> Hamilton Decomposition Equivalence
-- ============================================================================

private lemma two_reg_other_neighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {u v : W} (huv : H.Adj u v) :
    ∃! w : W, H.Adj v w ∧ w ≠ u := by
  have hcard : (H.neighborFinset v).card = 2 :=
    (H.card_neighborFinset_eq_degree v).trans (hreg v)
  have hu : u ∈ H.neighborFinset v := (H.mem_neighborFinset v u).mpr huv.symm
  have herase : ((H.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
  refine ⟨w, ?_, ?_⟩
  · have hmem : w ∈ (H.neighborFinset v).erase u := by rw [hw]; exact Finset.mem_singleton_self w
    rw [Finset.mem_erase, H.mem_neighborFinset] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · intro x ⟨hvx, hxu⟩
    have hmem : x ∈ (H.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hxu, (H.mem_neighborFinset v x).mpr hvx⟩
    rw [hw, Finset.mem_singleton] at hmem
    exact hmem

private lemma two_reg_neighbor_eq_or {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {v a b c : W} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) :
    c = a ∨ c = b := by
  by_cases hca : c = a
  · exact Or.inl hca
  · right
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg ha.symm
    exact (huniq c ⟨hc, hca⟩).trans (huniq b ⟨hb, hab.symm⟩).symm

private lemma walk_of_seq {W : Type*} {H : SimpleGraph W} (f : ℕ → W)
    (hadj : ∀ k, H.Adj (f k) (f (k + 1))) :
    ∀ a d : ℕ, ∃ p : H.Walk (f a) (f (a + d)),
      p.support = (List.range (d + 1)).map (fun k => f (a + k)) ∧
      p.edges = (List.range d).map (fun k => s(f (a + k), f (a + k + 1))) := by
  intro a d
  induction d with
  | zero =>
    exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨p, hsup, hedg⟩ := ih
    refine ⟨p.concat (hadj (a + d)), ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hsup]; simp [List.range_succ, Nat.add_assoc]
    · rw [SimpleGraph.Walk.edges_concat, hedg, List.range_succ, List.map_append]; simp [Nat.add_assoc]

private lemma exists_cycle_from_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2) (w₀ : W) :
    ∃ (L : ℕ) (f : ℕ → W), 3 ≤ L ∧ f 0 = w₀ ∧ f L = w₀ ∧
      (∀ k, H.Adj (f k) (f (k + 1))) ∧ (∀ k, f (k + 2) ≠ f k) ∧
      (∀ i j, i < L → j < L → f i = f j → i = j) ∧
      (∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v) := by
  classical
  have hdeg0 : (H.neighborFinset w₀).card = 2 :=
    (H.card_neighborFinset_eq_degree w₀).trans (hreg w₀)
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset w₀).card)
  have hw01 : H.Adj w₀ w₁ := (H.mem_neighborFinset w₀ w₁).mp hw₁
  let D := {q : W × W // H.Adj q.1 q.2}
  let step : D → D := fun q =>
    ⟨(q.1.2, (two_reg_other_neighbor H hreg q.2).choose),
      (two_reg_other_neighbor H hreg q.2).choose_spec.1.1⟩
  have hstep_ne : ∀ q : D, (step q).1.2 ≠ q.1.1 := fun q =>
    (two_reg_other_neighbor H hreg q.2).choose_spec.1.2
  have hstep_inj : Function.Injective step := by
    intro q₁ q₂ hq
    have h12 : q₁.1.2 = q₂.1.2 := congrArg (fun x => x.1.1) hq
    have h23 : (step q₁).1.2 = (step q₂).1.2 := congrArg (fun x => x.1.2) hq
    apply Subtype.ext; apply Prod.ext _ h12
    have hne1 : q₁.1.1 ≠ (step q₁).1.2 := (hstep_ne q₁).symm
    have hne2 : q₂.1.1 ≠ (step q₁).1.2 := by rw [h23]; exact (hstep_ne q₂).symm
    have hadj1 : H.Adj q₁.1.2 q₁.1.1 := q₁.2.symm
    have hadj2 : H.Adj q₁.1.2 q₂.1.1 := by rw [h12]; exact q₂.2.symm
    have hadj3 : H.Adj q₁.1.2 (step q₁).1.2 := (step q₁).2
    obtain ⟨w, _, huniq⟩ := two_reg_other_neighbor H hreg hadj3.symm
    exact (huniq q₁.1.1 ⟨hadj1, hne1⟩).trans (huniq q₂.1.1 ⟨hadj2, hne2⟩).symm
  let q₀ : D := ⟨(w₀, w₁), hw01⟩
  let f : ℕ → W := fun k => (step^[k] q₀).1.1
  have hf_snd : ∀ k, (step^[k] q₀).1.2 = f (k + 1) := by
    intro k; change (step^[k] q₀).1.2 = (step^[k + 1] q₀).1.1
    rw [Function.iterate_succ_apply']
  have hf0 : f 0 = w₀ := rfl
  have hf1 : f 1 = w₁ := rfl
  have hf_adj : ∀ k, H.Adj (f k) (f (k + 1)) := fun k => by
    rw [← hf_snd k]; exact (step^[k] q₀).2
  have hf_ne2 : ∀ k, f (k + 2) ≠ f k := by
    intro k
    have h1 := hstep_ne (step^[k] q₀)
    have h2 : (step (step^[k] q₀)).1.2 = f (k + 2) := by
      have : step (step^[k] q₀) = step^[k + 1] q₀ := (Function.iterate_succ_apply' step k q₀).symm
      rw [this, hf_snd (k + 1)]
    rwa [h2] at h1
  have hex_ret : ∃ k : ℕ, 0 < k ∧ f k = w₀ := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => step^[k] q₀)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    have hdiff : step^[b - a] q₀ = q₀ := by
      have h1 : step^[a] (step^[b - a] q₀) = step^[a] q₀ := by
        rw [← Function.iterate_add_apply, show a + (b - a) = b by omega, heq]
      exact (hstep_inj.iterate a) h1
    refine ⟨b - a, by omega, ?_⟩
    change (step^[b - a] q₀).1.1 = w₀
    rw [hdiff]
  let L : ℕ := Nat.find hex_ret
  have hL_pos : 0 < L := (Nat.find_spec hex_ret).1
  have hL_eq : f L = w₀ := (Nat.find_spec hex_ret).2
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h =>
    Nat.find_min hex_ret hlt ⟨hk, h⟩
  have hL_ge3 : 3 ≤ L := by
    by_contra hlt
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1, hf1] at hL_eq; exact hw01.ne' hL_eq
    · have hne := hf_ne2 0; rw [hf0] at hne; rw [h2] at hL_eq; exact hne hL_eq
  have hf_inj : ∀ i j, i < L → j < L → f i = f j → i = j := by
    by_contra hno; push Not at hno
    have hex_j : ∃ j, j < L ∧ ∃ i, i < j ∧ f i = f j := by
      obtain ⟨i, j, hi, hj, heq, hne⟩ := hno
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j, hj, i, hlt, heq⟩
      · exact ⟨i, hi, j, hgt, heq.symm⟩
    set j := Nat.find hex_j
    have hj_lt : j < L := (Nat.find_spec hex_j).1
    obtain ⟨i, hij, hfi⟩ := (Nat.find_spec hex_j).2
    have hi_pos : 0 < i := by
      by_contra h0; have hi0 : i = 0 := by omega
      rw [hi0, hf0] at hfi; exact hL_min j (by omega) hj_lt hfi.symm
    have hadj_im1 : H.Adj (f i) (f (i - 1)) := by
      have := (hf_adj (i - 1)).symm; rwa [show i - 1 + 1 = i by omega] at this
    have hadj_ip1 : H.Adj (f i) (f (i + 1)) := hf_adj i
    have hadj_jm1 : H.Adj (f i) (f (j - 1)) := by
      rw [hfi]; have := (hf_adj (j - 1)).symm; rwa [show j - 1 + 1 = j by omega] at this
    have hne_im1_ip1 : f (i - 1) ≠ f (i + 1) := by
      have := hf_ne2 (i - 1); rw [show i - 1 + 2 = i + 1 by omega] at this; exact this.symm
    rcases two_reg_neighbor_eq_or H hreg hadj_im1 hadj_ip1 hadj_jm1 hne_im1_ip1 with hc1 | hc2
    · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i - 1, by omega, hc1.symm⟩
    · by_cases heq_idx : i + 1 = j - 1
      · have hj_eq : Nat.find hex_j = i + 2 := by change j = i + 2; omega
        rw [hj_eq] at hfi; exact hf_ne2 i hfi.symm
      · rcases lt_or_gt_of_ne heq_idx with hlt | hgt
        · exact Nat.find_min hex_j (show j - 1 < j by omega) ⟨by omega, i + 1, hlt, hc2.symm⟩
        · have hj_eq : Nat.find hex_j = i + 1 := by change j = i + 1; omega
          rw [hj_eq] at hfi; exact (hf_adj i).ne hfi
  have hclosed : ∀ k < L, ∀ v, H.Adj (f k) v → ∃ j < L, f j = v := by
    intro k hk v huv
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨L - 1, by omega, rfl⟩
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · exact ⟨k - 1, by omega, rfl⟩
      · by_cases hlast : k + 1 = L
        · rw [hlast, hL_eq, ← hf0]; exact ⟨0, hL_pos, rfl⟩
        · exact ⟨k + 1, by omega, rfl⟩
  exact ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩

private lemma exists_ham_cycle_of_two_regular_connected {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card W)
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) :
    ∃ (w₀ : W) (p : H.Walk w₀ w₀),
      p.IsHamiltonianCycle ∧ ∀ e, e ∈ p.edges ↔ e ∈ H.edgeSet := by
  classical
  obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨L, f, hL_ge3, hf0, hL_eq, hf_adj, hf_ne2, hf_inj, hclosed⟩ :=
    exists_cycle_from_two_regular H hreg w₀
  have hL_pos : 0 < L := by omega
  have hL_min : ∀ k, 0 < k → k < L → f k ≠ w₀ := fun k hk hlt h => by
    have := hf_inj k 0 hlt hL_pos (h.trans hf0.symm); omega
  have hf_surj : ∀ w : W, ∃ k < L, f k = w := by
    let S : Set W := {w | ∃ k < L, f k = w}
    have hS_closed : ∀ u v, u ∈ S → H.Adj u v → v ∈ S := by
      intro u v ⟨k, hk, hku⟩ huv; subst hku; exact hclosed k hk v huv
    intro w
    obtain ⟨walk⟩ := hconn w₀ w
    have hwalk : ∀ {a b : W} (q : H.Walk a b), a ∈ S → b ∈ S := by
      intro a b q; induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hS_closed _ _ ha hadj)
    exact hwalk walk ⟨0, hL_pos, hf0⟩
  obtain ⟨p0, hsup0, hedg0⟩ := walk_of_seq f hf_adj 0 L
  let p : H.Walk w₀ w₀ := p0.copy hf0 (by simpa using hL_eq)
  have hp_sup : p.support = (List.range (L + 1)).map f := by
    rw [SimpleGraph.Walk.support_copy, hsup0]; simp
  have hp_edg : p.edges = (List.range L).map (fun k => s(f k, f (k + 1))) := by
    rw [SimpleGraph.Walk.edges_copy, hedg0]; simp
  have hp_tail : p.support.tail = (List.range L).map (fun k => f (k + 1)) := by
    rw [hp_sup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]; rfl
  have hp_tail_nodup : p.support.tail.Nodup := by
    rw [hp_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb
    by_cases haL : a + 1 = L
    · by_cases hbL : b + 1 = L
      · omega
      · rw [haL, hL_eq] at hab; exact absurd hab.symm (hL_min (b + 1) (by omega) (by omega))
    · by_cases hbL : b + 1 = L
      · rw [hbL, hL_eq] at hab; exact absurd hab (hL_min (a + 1) (by omega) (by omega))
      · have := hf_inj (a + 1) (b + 1) (by omega) (by omega) hab; omega
  have hp_edg_nodup : p.edges.Nodup := by
    rw [hp_edg, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab; rw [List.mem_range] at ha hb; rw [Sym2.eq_iff] at hab
    rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hf_inj a b ha hb h1
    · by_cases hb1 : b + 1 = L
      · rw [hb1, hL_eq, ← hf0] at h1
        have ha0 : a = 0 := hf_inj a 0 ha hL_pos h1
        rw [ha0, Nat.zero_add] at h2
        have := hf_inj 1 b (by omega) hb h2; omega
      · have hab1 : a = b + 1 := hf_inj a (b + 1) ha (by omega) h1
        by_cases ha1 : a + 1 = L
        · rw [ha1, hL_eq, ← hf0] at h2
          have hb0 : b = 0 := (hf_inj 0 b hL_pos hb h2).symm; omega
        · have := hf_inj (a + 1) b (by omega) hb h2; omega
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    have hlen : p.length = 0 := by rw [hnil]; rfl
    have hlen2 : p.length = L := by
      have := SimpleGraph.Walk.length_edges p
      rw [hp_edg, List.length_map, List.length_range] at this; exact this.symm
    omega
  have hp_cyc : p.IsCycle := ⟨⟨⟨hp_edg_nodup⟩, hp_ne_nil⟩, hp_tail_nodup⟩
  have hp_tail_sup : p.tail.support = p.support.tail :=
    p.support_tail_of_not_nil hp_cyc.not_nil
  have hp_ham : p.tail.IsHamiltonian := by
    intro v; rw [hp_tail_sup]
    obtain ⟨k, hk, hkv⟩ := hf_surj v
    have hmem : v ∈ p.support.tail := by
      rw [hp_tail, List.mem_map]
      by_cases hk0 : k = 0
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, ← hk0, hkv]
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, hkv]
    exact List.count_eq_one_of_mem hp_tail_nodup hmem
  refine ⟨w₀, p, ⟨hp_cyc, hp_ham⟩, fun e => ⟨fun he => p.edges_subset_edgeSet he, fun he => ?_⟩⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : H.Adj u v := H.mem_edgeSet.mp he
    obtain ⟨k, hk, rfl⟩ := hf_surj u
    rw [hp_edg, List.mem_map]
    by_cases hk0 : k = 0
    · subst hk0
      have hadj1 : H.Adj (f 0) (f 1) := hf_adj 0
      have hadjL : H.Adj (f 0) (f (L - 1)) := by
        rw [hf0, ← hL_eq]; have := (hf_adj (L - 1)).symm
        rwa [show L - 1 + 1 = L by omega] at this
      have hne1L : f 1 ≠ f (L - 1) := fun h => by
        have := hf_inj 1 (L - 1) (by omega) (by omega) h; omega
      rcases two_reg_neighbor_eq_or H hreg hadj1 hadjL huv hne1L with rfl | rfl
      · exact ⟨0, List.mem_range.mpr hL_pos, rfl⟩
      · refine ⟨L - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show L - 1 + 1 = L by omega, hL_eq, ← hf0, Sym2.eq_swap]
    · have hadj_km1 : H.Adj (f k) (f (k - 1)) := by
        have := (hf_adj (k - 1)).symm; rwa [show k - 1 + 1 = k by omega] at this
      have hadj_kp1 : H.Adj (f k) (f (k + 1)) := hf_adj k
      have hne_km1_kp1 : f (k - 1) ≠ f (k + 1) := by
        have := hf_ne2 (k - 1); rw [show k - 1 + 2 = k + 1 by omega] at this; exact this.symm
      rcases two_reg_neighbor_eq_or H hreg hadj_km1 hadj_kp1 huv hne_km1_kp1 with rfl | rfl
      · refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        rw [show k - 1 + 1 = k by omega, Sym2.eq_swap]
      · exact ⟨k, List.mem_range.mpr hk, rfl⟩

private lemma mapLe_edges {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).edges = p.edges := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).edges = p.edges
  rw [SimpleGraph.Walk.edges_map]; simp

private lemma mapLe_support {W : Type*} {H P : SimpleGraph W} (hle : H ≤ P)
    {x y : W} (p : H.Walk x y) : (p.mapLe hle).support = p.support := by
  change (p.map (SimpleGraph.Hom.ofLE hle)).support = p.support
  rw [SimpleGraph.Walk.support_map]; exact List.map_id p.support

private lemma walk_support_tail_map {W₁ W₂ : Type*} {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (f : P₁ →g P₂) {x y : W₁} (p : P₁.Walk x y) :
    (p.map f).tail.support = p.tail.support.map f := by
  cases p with
  | nil => rfl
  | cons _ q => simp [SimpleGraph.Walk.support_map]

private lemma mapLe_isHamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {H P : SimpleGraph W} (hle : H ≤ P) {x : W} {p : H.Walk x x}
    (hp : p.IsHamiltonianCycle) : (p.mapLe hle).IsHamiltonianCycle := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · rw [mapLe_edges]; exact hp.1.1.1.edges_nodup
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp [SimpleGraph.Walk.mapLe] at hnil
    · rw [mapLe_support]; exact hp.1.2
  · intro v
    change List.count v (p.map (SimpleGraph.Hom.ofLE hle)).tail.support = 1
    rw [walk_support_tail_map]; simpa using hp.2 v

lemma hasHamiltonDecomposition_of_two_factors {W : Type} [Fintype W] [DecidableEq W]
    (P H₁ H₂ : SimpleGraph W) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (hcard : 3 ≤ Fintype.card W)
    (hle₁ : H₁ ≤ P) (hle₂ : H₂ ≤ P)
    (hdisj : ∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v))
    (hcov : ∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v)
    (hreg₁ : H₁.IsRegularOfDegree 2) (hreg₂ : H₂.IsRegularOfDegree 2)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) :
    HasHamiltonDecomposition P := by
  obtain ⟨x, a, ha_ham, ha_edg⟩ := exists_ham_cycle_of_two_regular_connected H₁ hcard hreg₁ hconn₁
  obtain ⟨y, b, hb_ham, hb_edg⟩ := exists_ham_cycle_of_two_regular_connected H₂ hcard hreg₂ hconn₂
  refine ⟨x, y, a.mapLe hle₁, b.mapLe hle₂,
    mapLe_isHamiltonianCycle hle₁ ha_ham, mapLe_isHamiltonianCycle hle₂ hb_ham, ?_⟩
  intro e he
  rw [mapLe_edges, mapLe_edges, ha_edg, hb_edg]
  induction e using Sym2.ind with
  | _ u v =>
    have hp : P.Adj u v := P.mem_edgeSet.mp he
    simp only [SimpleGraph.mem_edgeSet]
    exact ⟨fun h1 h2 => hdisj u v ⟨h1, h2⟩, fun hnot2 => (hcov u v hp).resolve_right hnot2⟩

private lemma hasHamiltonDecomposition_of_iso {W₁ W₂ : Type} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {P₁ : SimpleGraph W₁} {P₂ : SimpleGraph W₂}
    (e : P₁ ≃g P₂) (h : HasHamiltonDecomposition P₁) : HasHamiltonDecomposition P₂ := by
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := h
  have map_ham : ∀ {z : W₁} (p : P₁.Walk z z), p.IsHamiltonianCycle → (p.map e.toHom).IsHamiltonianCycle := by
    intro z p hp
    refine ⟨⟨⟨⟨?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_map]
      exact hp.1.1.1.edges_nodup.map (Sym2.map.injective e.injective)
    · intro hnil; apply hp.1.1.2
      cases p with
      | nil => rfl
      | cons _ _ => simp at hnil
    · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hp.1.2.map e.injective
    · intro v
      rw [walk_support_tail_map]
      have hcount := hp.2 (e.symm v)
      rw [← hcount]
      have h_eq : v = e (e.symm v) := (e.apply_symm_apply v).symm
      conv_lhs => rw [h_eq]
      exact List.count_map_of_injective p.tail.support e e.injective (e.symm v)
  refine ⟨e x, e y, a.map e.toHom, b.map e.toHom, map_ham a ha, map_ham b hb, ?_⟩
  intro ed hed
  induction ed using Sym2.ind with
  | _ u v =>
    have hpre : s(e.symm u, e.symm v) ∈ P₁.edgeSet := by
      rw [SimpleGraph.mem_edgeSet] at hed ⊢
      exact e.symm.map_rel_iff.mpr (by simpa using hed)
    have hmem_iff : ∀ {z : W₁} (p : P₁.Walk z z),
        s(u, v) ∈ (p.map e.toHom).edges ↔ s(e.symm u, e.symm v) ∈ p.edges := by
      intro z p; rw [SimpleGraph.Walk.edges_map, List.mem_map]
      exact ⟨fun ⟨ed', hed', heq⟩ => by
               have hinj : Sym2.map e ed' = Sym2.map e s(e.symm u, e.symm v) := by simpa using heq
               rwa [← Sym2.map.injective e.injective hinj],
             fun hmem => ⟨s(e.symm u, e.symm v), hmem, by simp⟩⟩
    rw [hmem_iff a, hmem_iff b]; exact hab _ hpre

-- Converse: a Hamiltonian cycle induces a connected 2-regular subgraph
def walkGraph {W : Type*} {P : SimpleGraph W} {z : W} (p : P.Walk z z) : SimpleGraph W where
  Adj u v := s(u, v) ∈ p.edges
  symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun _ h => P.irrefl (p.adj_of_mem_edges h)⟩

private lemma walk_exists_concat {W : Type*} {P : SimpleGraph W} :
    ∀ {a b : W} (q : P.Walk a b), ¬ q.Nil → ∃ (v : W) (q' : P.Walk a v) (h : P.Adj v b),
      q = q'.concat h := by
  intro a b q hne
  induction q with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hne
  | @cons u v w huv r ih =>
    cases r with
    | nil => exact ⟨u, SimpleGraph.Walk.nil, huv, rfl⟩
    | @cons _ v' _ hv' r' =>
      obtain ⟨t, q', ht, heq⟩ := ih (by intro h; cases h)
      refine ⟨t, SimpleGraph.Walk.cons huv q', ht, ?_⟩
      rw [heq]; rfl

private lemma walk_mem_support_of_mem_edges {W : Type*} {P : SimpleGraph W}
    {a b u v : W} (q : P.Walk a b) (he : s(u, v) ∈ q.edges) :
    u ∈ q.support ∧ v ∈ q.support := by
  induction q with
  | nil => simp at he
  | @cons x y z hxy r ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hr
    · exact ⟨by simp, by simp [SimpleGraph.Walk.start_mem_support]⟩
    · exact ⟨by simp [SimpleGraph.Walk.start_mem_support], by simp⟩
    · obtain ⟨hu, hv⟩ := ih hr
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩

private lemma walk_not_mem_edges_of_not_mem_support {W : Type*} {P : SimpleGraph W}
    {a b w z : W} (q : P.Walk a b) (hw : w ∉ q.support) : s(w, z) ∉ q.edges :=
  fun h => hw (walk_mem_support_of_mem_edges q h).1

private lemma walk_nil_of_closed_nodup {W : Type*} {P : SimpleGraph W} {a : W}
    (q : P.Walk a a) (hnd : q.support.Nodup) : q = SimpleGraph.Walk.nil := by
  cases q with
  | nil => rfl
  | cons h r =>
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    exact absurd r.end_mem_support hnd.1

private lemma walk_reachable_in_walkGraph {W : Type*} {P : SimpleGraph W} {z : W}
    (p : P.Walk z z) :
    ∀ {a b : W} (q : P.Walk a b), (∀ e ∈ q.edges, e ∈ p.edges) →
      (walkGraph p).Reachable a b := by
  intro a b q hsub
  induction q with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv r ih =>
    have hadj : (walkGraph p).Adj u v := hsub s(u, v) (by simp)
    exact hadj.reachable.trans (ih fun e he => hsub e (by simp [he]))

lemma walkGraph_connected_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).Connected := by
  have : Nonempty W := ⟨z⟩
  refine ⟨fun u v => ?_⟩
  have reach_z : ∀ w : W, (walkGraph p).Reachable z w := by
    intro w
    have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hsub : ∀ e ∈ (p.takeUntil w hw).edges, e ∈ p.edges := by
      intro e he
      have hspec := p.take_spec hw
      rw [← hspec, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ he
    exact walk_reachable_in_walkGraph p (p.takeUntil w hw) hsub
  exact (reach_z u).symm.trans (reach_z v)

lemma walkGraph_regular_of_ham {W : Type*} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} {z : W} (p : P.Walk z z) [DecidableRel (walkGraph p).Adj]
    (hcard : 3 ≤ Fintype.card W) (hp : p.IsHamiltonianCycle) :
    (walkGraph p).IsRegularOfDegree 2 := by
  classical
  have hlen_tail : p.support.tail.length = Fintype.card W := by
    have hts : p.tail.support = p.support.tail :=
      p.support_tail_of_not_nil hp.1.not_nil
    rw [← hts]
    have hperm : p.tail.support.Nodup := by rw [hts]; exact hp.1.2
    have hall : ∀ w : W, w ∈ p.tail.support := fun w =>
      List.count_pos_iff.mp (by have := hp.2 w; omega)
    have hset : p.tail.support.toFinset = Finset.univ := by
      ext w; simp [hall w]
    rw [← List.toFinset_card_of_nodup hperm, hset, Finset.card_univ]
  intro w
  rw [← (walkGraph p).card_neighborFinset_eq_degree]
  by_cases hwz : w = z
  · subst hwz
    cases p with
    | nil => exact absurd rfl hp.1.1.2
    | @cons _ u _ hzu q₁ =>
      have hq₁_ne : ¬ q₁.Nil := fun h => hzu.ne h.eq.symm
      obtain ⟨v, q₂, hvz, rfl⟩ := walk_exists_concat q₁ hq₁_ne
      have hnd : (q₂.support ++ [w]).Nodup := by
        simpa [SimpleGraph.Walk.support_concat] using hp.1.2
      have hw_not_q2 : w ∉ q₂.support := by
        rw [List.nodup_append] at hnd
        intro h; exact hnd.2.2 w h w (by simp) rfl
      have huv : u ≠ v := by
        intro h; subst h
        have hq2_nd : q₂.support.Nodup := (List.nodup_append.mp hnd).1
        have hq2_nil := walk_nil_of_closed_nodup q₂ hq2_nd
        subst hq2_nil
        simp [SimpleGraph.Walk.support_concat] at hlen_tail
        omega
      have hnb : (walkGraph (SimpleGraph.Walk.cons hzu (q₂.concat hvz))).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph _).mem_neighborFinset]
        simp only [walkGraph, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_concat,
          List.concat_eq_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h1 | hq | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl rfl
            · exact absurd h1 hzu.ne
          · exact absurd hq (walk_not_mem_edges_of_not_mem_support q₂ hw_not_q2)
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 hvz.ne'
            · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
      rw [hnb, Finset.card_pair huv]
  · have hcnt : List.count w p.tail.support = 1 := hp.2 w
    have hw_tail : w ∈ p.tail.support := List.count_pos_iff.mp (by omega)
    have hw : w ∈ p.support :=
      p.cons_support_tail hp.1.not_nil ▸ List.mem_cons_of_mem _ hw_tail
    have hq₁_ne : ¬ (p.takeUntil w hw).Nil := fun h => hwz h.eq.symm
    have hq₂_ne : ¬ (p.dropUntil w hw).Nil := fun h => hwz h.eq
    obtain ⟨u, r₁, huw, hr₁⟩ := walk_exists_concat (p.takeUntil w hw) hq₁_ne
    have hspec : (r₁.concat huw).append (p.dropUntil w hw) = p := by
      rw [← hr₁]; exact p.take_spec hw
    generalize hq₂_def : p.dropUntil w hw = q₂ at hspec hq₂_ne
    cases q₂ with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hq₂_ne
    | @cons _ v _ hwv r₂ =>
      have hp_eq : p = (r₁.concat huw).append (SimpleGraph.Walk.cons hwv r₂) := hspec.symm
      have hsup_eq : p.support = r₁.support ++ w :: r₂.support := by
        rw [hp_eq, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_concat]
        simp
      have hr1_cons : r₁.support = z :: r₁.support.tail := by
        cases r₁ <;> rfl
      have htail_eq : p.support.tail = r₁.support.tail ++ w :: r₂.support := by
        rw [hsup_eq, hr1_cons]; simp
      have hnd : (r₁.support.tail ++ w :: r₂.support).Nodup := by
        rw [← htail_eq]; exact hp.1.2
      have hnd_parts := List.nodup_append.mp hnd
      have hw_not_r1_tail : w ∉ r₁.support.tail := fun h =>
        hnd_parts.2.2 w h w (by simp) rfl
      have hw_not_r1 : w ∉ r₁.support := by
        rw [hr1_cons, List.mem_cons]; rintro (rfl | h)
        · exact hwz rfl
        · exact hw_not_r1_tail h
      have hw_not_r2 : w ∉ r₂.support := (List.nodup_cons.mp hnd_parts.2.1).1
      have huv : u ≠ v := by
        intro h; subst h
        by_cases huz : u = z
        · subst huz
          have hr1_nil : r₁ = SimpleGraph.Walk.nil := by
            cases r₁ with
            | nil => rfl
            | cons h' s =>
              have hmem1 : u ∈ (SimpleGraph.Walk.cons h' s).support.tail := s.end_mem_support
              have hmem2 : u ∈ r₂.support := r₂.start_mem_support
              exact absurd rfl (hnd_parts.2.2 u hmem1 u (List.mem_cons_of_mem _ hmem2))
          have hr2_nil : r₂ = SimpleGraph.Walk.nil :=
            walk_nil_of_closed_nodup r₂ (List.nodup_cons.mp hnd_parts.2.1).2
          rw [htail_eq, hr1_nil, hr2_nil] at hlen_tail
          simp at hlen_tail; omega
        · have hu_r1 : u ∈ r₁.support.tail := by
            have := r₁.end_mem_support
            rw [hr1_cons, List.mem_cons] at this
            exact this.resolve_left huz
          have hu_r2 : u ∈ r₂.support := r₂.start_mem_support
          exact hnd_parts.2.2 u hu_r1 u (List.mem_cons_of_mem _ hu_r2) rfl
      have hedg_eq : p.edges = r₁.edges ++ [s(u, w), s(w, v)] ++ r₂.edges := by
        rw [hp_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_concat,
          SimpleGraph.Walk.edges_cons]
        simp [List.append_assoc]
      have hnb : (walkGraph p).neighborFinset w = {u, v} := by
        ext t
        rw [(walkGraph p).mem_neighborFinset]
        simp only [walkGraph, hedg_eq, List.mem_append, List.mem_cons, List.mem_nil_iff,
          or_false, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hr1 | h1 | h2) | hr2)
          · exact absurd hr1 (walk_not_mem_edges_of_not_mem_support r₁ hw_not_r1)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨h1, _⟩ | ⟨_, rfl⟩
            · exact absurd h1 huw.ne'
            · exact Or.inl rfl
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inr rfl
            · exact absurd h1 hwv.ne
          · exact absurd hr2 (walk_not_mem_edges_of_not_mem_support r₂ hw_not_r2)
        · rintro (rfl | rfl)
          · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
          · exact Or.inl (Or.inr (Or.inr rfl))
      rw [hnb, Finset.card_pair huv]

private lemma two_factors_of_hasHamiltonDecomposition {W : Type} [Fintype W] [DecidableEq W]
    {P : SimpleGraph W} (hcard : 3 ≤ Fintype.card W) (hdec : HasHamiltonDecomposition P) :
    ∃ (H₁ H₂ : SimpleGraph W),
      H₁ ≤ P ∧ H₂ ≤ P ∧
      (∀ u v, ¬ (H₁.Adj u v ∧ H₂.Adj u v)) ∧
      (∀ u v, P.Adj u v → H₁.Adj u v ∨ H₂.Adj u v) ∧
      (letI := Classical.decRel H₁.Adj; H₁.IsRegularOfDegree 2) ∧
      (letI := Classical.decRel H₂.Adj; H₂.IsRegularOfDegree 2) ∧
      H₁.Connected ∧ H₂.Connected := by
  classical
  obtain ⟨x, y, a, b, ha, hb, hab⟩ := hdec
  refine ⟨walkGraph a, walkGraph b,
    fun u v h => a.adj_of_mem_edges h, fun u v h => b.adj_of_mem_edges h,
    fun u v ⟨h1, h2⟩ => ((hab s(u, v) (a.edges_subset_edgeSet h1)).mp h1) h2,
    fun u v hp => by
      by_cases h1 : s(u, v) ∈ a.edges
      · exact Or.inl h1
      · right; by_contra h2; exact h1 ((hab s(u, v) hp).mpr h2),
    walkGraph_regular_of_ham a hcard ha, walkGraph_regular_of_ham b hcard hb,
    walkGraph_connected_of_ham a ha, walkGraph_connected_of_ham b hb⟩


end PrismCycle
