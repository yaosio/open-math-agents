import Mathlib


/-!
# Hoàng-Reed Conjecture

Source: https://www.openproblemgarden.org/op/hoand_reed_conjecture
Credit: @LAPRAI

Conjecture (Hoàng–Reed): every digraph in which each vertex has outdegree at least `k` contains
`k` directed cycles `C₁, …, C_k` such that `C_j` meets `C₁ ∪ ⋯ ∪ C_{j-1}` in at most one vertex,
for `2 ≤ j ≤ k`.

## Encoding

* Digraphs are finite, nonempty Mathlib `Digraph`s without loops (opposite arcs `u → v`,
  `v → u` are allowed and form a directed cycle of length `2`). For the empty digraph the degree
  condition holds vacuously and there is no cycle, so it is excluded.
* A directed cycle of length `ℓ ≥ 2` is an injective sequence `c 0, …, c (ℓ-1)` with an arc from
  each `c i` to `c (i + 1 mod ℓ)`; its vertex set is the range of `c`.
* The cycles are indexed by `j : Fin k`; the condition for `j` (vacuous for the first cycle) is
  that the vertex set of `C_j` shares at most one vertex with the union of those of the `C_i`,
  `i < j`.
-/

namespace OMA.S_opg_hoand_reed_conjecture

/-- The outdegree of `v`. -/
def outdegree {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter (fun w => G.Adj v w)).card

/-- `c` is a directed cycle of `G` of length `ℓ ≥ 2`. -/
def IsDirectedCycle {V : Type} (G : Digraph V) {ℓ : ℕ} (c : Fin ℓ → V) : Prop :=
  2 ≤ ℓ ∧ Function.Injective c ∧ ∀ i : Fin ℓ, G.Adj (c i) (c (finRotate ℓ i))

/-- **Hoàng–Reed conjecture.** -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
  sorry

end OMA.S_opg_hoand_reed_conjecture


/-!
# Gluing Hoàng–Reed packings through one vertex

In a counterexample of minimum k, any two nonempty induced subdigraphs
of minimum outdegrees r,s > 0 with r+s=k must share at least two vertices.
The sets need not cover the graph. For instance every induced subdigraph
of minimum outdegree k-1 (k ≥ 2) meets every directed cycle at least twice.

In addition every nonempty proper induced subdigraph of a counterexample
minimising k plus the order must have minimum outdegree below k. The two
residual cases separate graphs with and without a directed triangle.

The two smaller packings cannot simply be concatenated. The last member
of the second packing might meet both the first packing and its own
predecessors at different vertices. In this case move it immediately
after the first packing and recurse on the shortened second packing.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R3
open OMA.S_opg_hoand_reed_conjecture

private theorem appendBlock {V : Type} [Fintype V] {m : ℕ}
    (P : Set V → Prop) (A : Fin m → Set V) (X : Set V)
    (pa : ∀ i, P (A i)) (px : P X)
    (ha : ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    (hx : (X ∩ ⋃ i, A i).ncard ≤ 1) :
    ∃ B : Fin (m + 1) → Set V, (∀ i, P (B i)) ∧
      (∀ j, (B j ∩ ⋃ i, ⋃ (_ : i < j), B i).ncard ≤ 1) ∧
      (⋃ i, B i) ⊆ (⋃ i, A i) ∪ X := by
  let B : Fin (m + 1) → Set V := Fin.snoc A X
  have bc (i : Fin m) : B i.castSucc = A i := by simp [B]
  have bl : B (Fin.last m) = X := by simp [B]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => rwa [bl]
    | cast i => rw [bc]; exact pa i
  · intro j
    cases j using Fin.lastCases with
    | last =>
      rw [bl]
      refine (Set.ncard_le_ncard ?_).trans hx
      rintro x ⟨h, hx'⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨hlt, hi⟩ := Set.mem_iUnion.mp hi
      refine ⟨h, ?_⟩
      cases i using Fin.lastCases with
      | last => exact (lt_irrefl _ hlt).elim
      | cast i => rw [bc] at hi; exact Set.mem_iUnion.mpr ⟨i, hi⟩
    | cast j =>
      rw [bc]
      refine (Set.ncard_le_ncard ?_).trans (ha j)
      rintro x ⟨h, hx'⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨hlt, hi⟩ := Set.mem_iUnion.mp hi
      refine ⟨h, ?_⟩
      cases i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hlt).elim
      | cast i =>
        rw [bc] at hi
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_castSucc_iff.mp hlt, hi⟩⟩
  · intro x hx'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
    cases i using Fin.lastCases with
    | last => rw [bl] at hi; exact Or.inr hi
    | cast i => rw [bc] at hi; exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)

private theorem glue {V : Type} [Fintype V] {m n : ℕ}
    (P : Set V → Prop) (A : Fin m → Set V) (B : Fin n → Set V)
    (pa : ∀ i, P (A i)) (pb : ∀ i, P (B i))
    (ha : ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    (hb : ∀ j, (B j ∩ ⋃ i, ⋃ (_ : i < j), B i).ncard ≤ 1)
    (h : ((⋃ i, A i) ∩ ⋃ i, B i).ncard ≤ 1) :
    ∃ C : Fin (m + n) → Set V, (∀ i, P (C i)) ∧
      (∀ j, (C j ∩ ⋃ i, ⋃ (_ : i < j), C i).ncard ≤ 1) ∧
      (⋃ i, C i) ⊆ (⋃ i, A i) ∪ ⋃ i, B i := by
  induction n generalizing m with
  | zero => exact ⟨A, pa, ha, Set.subset_union_left⟩
  | succ n ih =>
    let F (i : Fin n) := B i.castSucc
    let X := B (Fin.last n)
    have pf (i) : P (F i) := pb _
    have px : P X := pb _
    have sub : (⋃ i, F i) ⊆ ⋃ i, B i := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i.castSucc, hi⟩
    have sx : X ⊆ ⋃ i, B i := Set.subset_iUnion B _
    have hf (j) : (F j ∩ ⋃ i, ⋃ (_ : i < j), F i).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard ?_).trans (hb j.castSucc)
      rintro x ⟨hj, hm⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      obtain ⟨lt, hi⟩ := Set.mem_iUnion.mp hi
      exact ⟨hj, Set.mem_iUnion.mpr ⟨i.castSucc,
        Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr lt, hi⟩⟩⟩
    have hx : (X ∩ ⋃ i, F i).ncard ≤ 1 := by
      refine (Set.ncard_le_ncard ?_).trans (hb (Fin.last n))
      rintro x ⟨hj, hm⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
      exact ⟨hj, Set.mem_iUnion.mpr ⟨i.castSucc,
        Set.mem_iUnion.mpr ⟨Fin.castSucc_lt_last i, hi⟩⟩⟩
    by_cases sep : ∃ v, v ∈ X ∧ v ∈ (⋃ i, A i) ∧ v ∉ (⋃ i, F i)
    · obtain ⟨v, vx, va, vf⟩ := sep
      have ax : (X ∩ ⋃ i, A i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans h
        exact fun _ z => ⟨z.2, sx z.1⟩
      obtain ⟨D, pd, hd, sd⟩ := appendBlock P A X pa px ha ax
      have df : ((⋃ i, D i) ∩ ⋃ i, F i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans hx
        rintro x ⟨xd, xf⟩
        rcases sd xd with xa | xx
        · have e : v = x := (Set.ncard_le_one_iff (Set.toFinite _)).mp h ⟨va, sx vx⟩ ⟨xa, sub xf⟩
          exact (vf (e.symm ▸ xf)).elim
        · exact ⟨xx, xf⟩
      rw [show m + (n + 1) = m + 1 + n by omega]
      obtain ⟨C, pc, hc, sc⟩ := ih D F pd pf hd hf df
      refine ⟨C, pc, hc, fun x xc => ?_⟩
      rcases sc xc with xd | xf
      · exact (sd xd).imp_right (fun xx => sx xx)
      · exact Or.inr (sub xf)
    · have af : ((⋃ i, A i) ∩ ⋃ i, F i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans h
        exact fun _ z => ⟨z.1, sub z.2⟩
      obtain ⟨D, pd, hd, sd⟩ := ih A F pa pf ha hf af
      have xd : (X ∩ ⋃ i, D i).ncard ≤ 1 := by
        refine (Set.ncard_le_ncard ?_).trans hx
        rintro x ⟨xx, xd⟩
        refine ⟨xx, ?_⟩
        rcases sd xd with xa | xf
        · exact Classical.byContradiction fun nf => sep ⟨x, xx, xa, nf⟩
        · exact xf
      obtain ⟨C, pc, hc, sc⟩ := appendBlock P D X pd px hd xd
      refine ⟨C, pc, hc, fun x xc => ?_⟩
      rcases sc xc with xd | xx
      · exact (sd xd).imp_right (fun xf => sub xf)
      · exact Or.inr (sx xx)

private theorem inside {N : ℕ}
    (ih : ∀ (m : ℕ), m < N → ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : Digraph V) [DecidableRel G.Adj] (k : ℕ), k + Fintype.card V = m →
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      ∃ A : Fin k → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1)
    {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (hl : ∀ v, ¬ G.Adj v v) (S : Finset V) (hs : S.Nonempty)
    (r : ℕ) (hr : r + S.card < N)
    (hd : ∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) :
    ∃ A : Fin r → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      (∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1) ∧
      (⋃ i, A i) ⊆ (S : Set V) := by
  classical
  let H : Digraph S := ⟨fun x y => G.Adj x.val y.val⟩
  let _ : DecidableRel H.Adj := fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))
  let _ : Nonempty S := ⟨⟨hs.choose, hs.choose_spec⟩⟩
  have deg (x : S) : r ≤ outdegree H x := by
    refine (hd x.val x.property).trans ?_
    unfold outdegree
    apply le_of_eq
    symm
    apply Finset.card_bij (fun y _ => y.val)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨y.property, (Finset.mem_filter.mp hy).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro y hy
      obtain ⟨h, e⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e⟩, rfl⟩
  obtain ⟨A, pa, ha⟩ := ih (r + S.card) hr S H r (by simp) (fun v => hl v.val) deg
  refine ⟨fun i => Subtype.val '' A i, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨l, c, hc, h⟩ := pa i
    refine ⟨l, Subtype.val ∘ c, ⟨hc.1, Subtype.val_injective.comp hc.2.1, hc.2.2⟩, ?_⟩
    simp only [Set.range_comp, h]
  · intro j
    have mem {v : V} (hv : v ∈ Subtype.val '' A j ∩ ⋃ i, ⋃ (_ : i < j), Subtype.val '' A i) :
        ∃ x : S, x ∈ A j ∩ ⋃ i, ⋃ (_ : i < j), A i ∧ x.val = v := by
      obtain ⟨⟨x, hx, rfl⟩, h⟩ := hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨lt, y, hy, he⟩ := Set.mem_iUnion.mp hi
      have e : y = x := Subtype.ext he
      subst y
      exact ⟨x, ⟨hx, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨lt, hy⟩⟩⟩, rfl⟩
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro a b ha' hb'
    obtain ⟨x, hx, rfl⟩ := mem ha'
    obtain ⟨y, hy, rfl⟩ := mem hb'
    exact congrArg Subtype.val ((Set.ncard_le_one_iff (Set.toFinite _)).mp (ha j) hx hy)
  · intro x hx
    obtain ⟨i, y, _, rfl⟩ := Set.mem_iUnion.mp hx
    exact y.property

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem inductionStep (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
      (k : ℕ), k + Fintype.card V = N →
      (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
      ∃ A : Fin k → Set V,
      (∀ i, ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = A i) ∧
      ∀ j, (A j ∩ ⋃ i, ⋃ (_ : i < j), A i).ncard ≤ 1 := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ k he hl hd
    by_cases small : ∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k
    · by_cases overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard
      · have result : ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1 := by
          by_cases h : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
          · exact h₂ V G k hl hd small overlap h
          · exact h₁ V G k hl hd small overlap h
        obtain ⟨len, C, hc, ho⟩ := result
        exact ⟨fun i => Set.range (C i), fun i => ⟨len i, C i, hc i, rfl⟩, ho⟩
      · push Not at overlap
        obtain ⟨S, T, r, s, hs, ht, hr, hp, eq, ds, dt, cut⟩ := overlap
        have bs := Finset.card_le_univ S
        have bt := Finset.card_le_univ T
        obtain ⟨A, pa, ha, sa⟩ := inside ih G hl S hs r (by omega) ds
        obtain ⟨B, pb, hb, sb⟩ := inside ih G hl T ht s (by omega) dt
        have meet : ((⋃ i, A i) ∩ ⋃ i, B i).ncard ≤ 1 := by
          refine (Set.ncard_le_ncard (Set.inter_subset_inter sa sb)).trans ?_
          omega
        obtain ⟨D, pd, hd', _⟩ := glue
          (fun X => ∃ l : ℕ, ∃ c : Fin l → V, IsDirectedCycle G c ∧ Set.range c = X)
          A B pa pb ha hb meet
        rw [← eq]
        exact ⟨D, pd, hd'⟩
    · push Not at small
      obtain ⟨S, hs, ht, ds⟩ := small
      obtain ⟨A, pa, ha, _⟩ := inside ih G hl S hs k (by omega) ds
      exact ⟨A, pa, ha⟩

theorem main : H1 → H2 → type_of% @OMA.S_opg_hoand_reed_conjecture.main := by
  intro h₁ h₂ V _ _ G _ k hl hd
  obtain ⟨A, pa, ha⟩ := inductionStep h₁ h₂ (k + Fintype.card V) V G k rfl hl hd
  choose len C hc eq using pa
  refine ⟨len, C, hc, ?_⟩
  intro j
  simp only [eq]
  exact ha j

end OMA.R_opg_hoand_reed_conjecture_R3


/-!
Split H2 at Fintype.card V = 10.
-/

namespace OMA.R_opg_hoand_reed_conjecture_R3_H2_R1

open OMA.S_opg_hoand_reed_conjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 10 < Fintype.card V → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3.H2 := by
  intro h1 h2 V _ _ G _ k
  by_cases h : Fintype.card V ≤ 10
  · exact h1 V G k h
  · exact h2 V G k (Nat.lt_of_not_ge h)

end OMA.R_opg_hoand_reed_conjecture_R3_H2_R1


namespace OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1
open OMA.S_opg_hoand_reed_conjecture Finset Function

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, 2 ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < 2) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = 2 →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = 2) →
    ∃ (len : Fin 2 → ℕ) (C : (j : Fin 2) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin 2, (Set.range (C j) ∩ ⋃ (i : Fin 2) (_ : i < j), Set.range (C i)).ncard ≤ 1

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (k : ℕ), 3 ≤ k → k ≤ 4 →
    Fintype.card V ≤ 10 → (∀ v, ¬ G.Adj v v) → (∀ v, k ≤ outdegree G v) →
    (∀ S : Finset V, S.Nonempty → S.card < Fintype.card V →
      ∃ v ∈ S, (S.filter fun w => G.Adj v w).card < k) →
    (∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ a b, G.Adj a b → ¬ G.Adj b a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k) →
    ∃ (len : Fin k → ℕ) (C : (j : Fin k) → Fin (len j) → V),
      (∀ j, IsDirectedCycle G (C j)) ∧
      ∀ j : Fin k, (Set.range (C j) ∩ ⋃ (i : Fin k) (_ : i < j), Set.range (C i)).ncard ≤ 1

section
variable {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]

private lemma oneCycle (loop : ∀ v, ¬ G.Adj v v) (deg : ∀ v, 1 ≤ outdegree G v) :
    ∃ m : ℕ, ∃ c : Fin m → V, IsDirectedCycle G c := by
  have next : ∀ x, ∃ y, G.Adj x y := by
    intro x
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (univ.filter (G.Adj x)).card from deg x)
    exact ⟨y,(mem_filter.mp hy).2⟩
  choose f hf using next
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : ℕ, i < j ∧ f^[i] a = f^[j] a := by
    obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] a)
    rcases ne.lt_or_gt with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  let b := f^[i] a
  have per : IsPeriodicPt f (j-i) b := by
    change f^[j-i] (f^[i] a) = f^[i] a
    rw [← iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
  let m := minimalPeriod f b
  have pos : 0 < m := per.minimalPeriod_pos (by omega)
  have two : 2 ≤ m := by
    by_contra bad
    have fixed : f b = b := minimalPeriod_eq_one_iff_isFixedPt.mp (show m = 1 by omega)
    have h := hf b
    rw [fixed] at h
    exact loop b h
  let c : Fin m → V := fun t => f^[t.val] b
  refine ⟨m,c,two,?_,?_⟩
  · exact fun s t h => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := f) (x := b) s.isLt t.isLt).mp h)
  intro t
  have : NeZero m := ⟨by omega⟩
  have rot : (finRotate m t).val = (t.val + 1) % m := by
    rw [finRotate_apply,Fin.val_add,Fin.val_one']
    exact Nat.add_mod_mod _ _ _
  change G.Adj (f^[t.val] b) (f^[(finRotate m t).val] b)
  rw [rot,show f^[(t.val+1)%m] b = f^[t.val+1] b from iterate_mod_minimalPeriod_eq,
    iterate_succ_apply']
  exact hf _

omit [Nonempty V] in
private lemma oriented (k : ℕ) (two : 2 ≤ k) (loop : ∀ v, ¬ G.Adj v v)
    (deg : ∀ v, k ≤ outdegree G v)
    (overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard) :
    ∀ a b, G.Adj a b → ¬ G.Adj b a := by
  classical
  intro a b ab ba
  have ne : b ≠ a := fun e => loop a (e ▸ ab)
  let S : Finset V := {a,b}
  let T := univ.erase a
  have ds : ∀ v ∈ S, 1 ≤ (S.filter fun w => G.Adj v w).card := by
    intro v hv
    apply card_pos.mpr
    rcases mem_insert.mp hv with h | h
    · subst v
      exact ⟨b,mem_filter.mpr ⟨by simp [S],ab⟩⟩
    · have e := mem_singleton.mp h
      subst v
      exact ⟨a,mem_filter.mpr ⟨by simp [S],ba⟩⟩
  have dt : ∀ v ∈ T, k-1 ≤ (T.filter fun w => G.Adj v w).card := by
    intro v _
    let N := univ.filter (G.Adj v)
    have sub : N ⊆ insert a (T.filter (G.Adj v)) := by
      intro x hx
      by_cases e : x = a
      · exact mem_insert.mpr (.inl e)
      exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨mem_erase.mpr ⟨e,mem_univ _⟩,(mem_filter.mp hx).2⟩))
    have lim := card_le_card sub
    rw [card_insert_of_notMem (fun h => (notMem_erase a univ) (mem_filter.mp h).1)] at lim
    have low : k ≤ N.card := deg v
    have le : k ≤ (T.filter fun w => G.Adj v w).card + 1 := low.trans lim
    omega
  have count := overlap S T 1 (k-1) ⟨a,by simp [S]⟩ ⟨b,by simp [T,ne]⟩
    (by omega) (by omega) (by omega) ds dt
  have sub : (S : Set V) ∩ (T : Set V) ⊆ {b} := by
    intro z hz
    exact mem_singleton.mp ((mem_insert.mp hz.1).resolve_left (mem_erase.mp hz.2).1)
  have upper := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at upper
  omega

private lemma upper (size : Fintype.card V ≤ 10) (k : ℕ)
    (loop : ∀ v, ¬ G.Adj v v) (deg : ∀ v, k ≤ outdegree G v)
    (asym : ∀ x y, G.Adj x y → ¬ G.Adj y x) : k ≤ 4 := by
  classical
  by_contra! high
  let I (v : V) := univ.filter (fun x => G.Adj x v)
  let O (v : V) := univ.filter (G.Adj v)
  have lt : (∑ v, (I v).card) < ∑ v, (O v).card := by
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro v _
    have sep : Disjoint (I v) (O v) := disjoint_left.mpr fun _ hx hy =>
      asym _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have miss : v ∉ I v ∪ O v := by simp [I,O,loop]
    have lim := (insert v (I v ∪ O v)).card_le_univ
    rw [card_insert_of_notMem miss,card_union_of_disjoint sep] at lim
    have low : k ≤ (O v).card := deg v
    omega
  apply lt.ne
  simp only [I,O,card_filter]
  rw [sum_comm]

-- After deleting two triangle vertices, minimum outdegree must
-- drop by two. Equality identifies a tight common predecessor.
omit [Nonempty V] in
private lemma witness (k : ℕ) (two : 2 ≤ k) (loop : ∀ v, ¬ G.Adj v v)
    (deg : ∀ v, k ≤ outdegree G v)
    (overlap : ∀ (S T : Finset V) (r s : ℕ), S.Nonempty → T.Nonempty →
      0 < r → 0 < s → r + s = k →
      (∀ v ∈ S, r ≤ (S.filter fun w => G.Adj v w).card) →
      (∀ v ∈ T, s ≤ (T.filter fun w => G.Adj v w).card) →
      2 ≤ ((S : Set V) ∩ (T : Set V)).ncard)
    (asym : ∀ a b, G.Adj a b → ¬ G.Adj b a)
    (a b c : V) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ outdegree G x = k := by
  classical
  let S : Finset V := {a,b,c}
  let T := univ.filter fun v => v ≠ a ∧ v ≠ b
  have ac : c ≠ a := by intro e; subst c; exact loop a ca
  have cb : c ≠ b := by intro e; subst c; exact loop b bc
  have ds : ∀ v ∈ S, 1 ≤ (S.filter fun w => G.Adj v w).card := by
    intro v hv
    apply card_pos.mpr
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with e | e | e
    · subst v; exact ⟨b,mem_filter.mpr ⟨by simp [S],ab⟩⟩
    · subst v; exact ⟨c,mem_filter.mpr ⟨by simp [S],bc⟩⟩
    · subst v; exact ⟨a,mem_filter.mpr ⟨by simp [S],ca⟩⟩
  obtain ⟨x,hx,low⟩ : ∃ x ∈ T, (T.filter fun y => G.Adj x y).card < k-1 := by
    by_contra! dt
    have many := overlap S T 1 (k-1) ⟨a,by simp [S]⟩
      ⟨c,mem_filter.mpr ⟨mem_univ _,ac,cb⟩⟩ (by omega) (by omega) (by omega) ds dt
    have sub : (S : Set V) ∩ (T : Set V) ⊆ {c} := by
      rintro z ⟨zs,zt⟩
      have h := (mem_filter.mp (show z ∈ T from zt)).2
      have m : z ∈ S := zs
      simpa [S,h.1,h.2] using m
    have le := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at le
    omega
  let F := T.filter fun y => G.Adj x y
  let N := univ.filter fun y => G.Adj x y
  have sub : N ⊆ insert a (insert b F) := by
    intro y hy
    by_cases ya : y = a
    · exact mem_insert.mpr (.inl ya)
    by_cases yb : y = b
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl yb)))
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ya,yb⟩,(mem_filter.mp hy).2⟩))))
  have lt : F.card < k-1 := low
  have bound : (insert a (insert b F)).card ≤ k := by
    have := card_insert_le a (insert b F)
    have h := card_insert_le b F
    omega
  have kN : k ≤ N.card := deg x
  have eq := eq_of_subset_of_card_le sub (bound.trans kN)
  have xa : G.Adj x a := (mem_filter.mp (show a ∈ N by rw [eq]; simp)).2
  have xb : G.Adj x b := (mem_filter.mp (show b ∈ N by rw [eq]; simp)).2
  obtain ⟨na,nb⟩ := (mem_filter.mp hx).2
  refine ⟨x,na,nb,?_,xa,xb,le_antisymm ((card_le_card sub).trans bound) kN⟩
  intro h
  subst x
  exact asym b c bc xb
end

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R3_H2_R1.H1 := by
  intro pair larger V _ _ G _ k size loop deg small overlap tri
  by_cases z : k = 0
  · subst k
    exact ⟨fun _ => 0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  by_cases o : k = 1
  · subst k
    obtain ⟨m,c,h⟩ := oneCycle G loop deg
    refine ⟨fun _ => m,fun _ => c,fun _ => h,?_⟩
    intro j
    have none : ∀ i : Fin 1, ¬ i < j := fun i => by omega
    simp [none]
  have asym := oriented G k (by omega) loop deg overlap
  have cap := upper G size k loop deg asym
  have tight := witness G k (by omega) loop deg overlap asym
  by_cases h : k = 2
  · subst k
    exact pair V G size loop deg small overlap tri asym tight
  · exact larger V G k (by omega) cap size loop deg small overlap tri asym tight

end OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1



-- Step opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1
-- Credit: @yaosio
-- Elementary triangle-corridor contradiction, for the k=2 reduction leaf.

open OMA.S_opg_hoand_reed_conjecture Finset Relation

theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro V _ _ G _ _hsize hloop hdeg hmin hoverlap htri _hanti hspecial
  classical
  exfalso
  obtain ⟨a,b,c,hab,hbc,hca⟩ := htri
  have hab' : a ≠ b := by
    intro h
    subst b
    exact hloop a hab
  let tri : Finset V := {a,b,c}
  have ma : a ∈ tri := by simp [tri]
  have mb : b ∈ tri := by simp [tri]
  have mc : c ∈ tri := by simp [tri]
  let E : V → V → Prop := fun u v => G.Adj u v ∧ v ∉ tri
  let R : V → V → Prop := Relation.ReflTransGen E
  have refl (u : V) : R u u := Relation.ReflTransGen.refl
  have trans {u v w : V} (huv : R u v) (hvw : R v w) : R u w :=
    Relation.ReflTransGen.trans huv hvw
  have tail {u v w : V} (huv : R u v) (hvw : E v w) : R u w :=
    Relation.ReflTransGen.tail huv hvw
  have intoTri {u v : V} (h : R u v) (hv : v ∈ tri) : u = v := by
    rcases Relation.ReflTransGen.cases_tail h with eq | ⟨w,_,hw⟩
    · exact eq.symm
    · change G.Adj w v ∧ v ∉ tri at hw
      exact False.elim (hw.2 hv)
  let A : Finset V := univ.filter fun v => ∃ z ∈ tri, R z v
  have memA (v : V) : v ∈ A ↔ ∃ z ∈ tri, R z v := by simp [A]
  have contained (v : V) (hv : v ∈ tri) : v ∈ A :=
    (memA v).mpr ⟨v,hv,refl v⟩
  have closed (u v : V) (hu : u ∈ A) (huv : G.Adj u v) : v ∈ A := by
    by_cases hv : v ∈ tri
    · exact contained v hv
    obtain ⟨z,hz,hzu⟩ := (memA u).mp hu
    exact (memA v).mpr ⟨z,hz,tail hzu ⟨huv,hv⟩⟩
  have allReach (v : V) : ∃ z ∈ tri, R z v := by
    apply (memA v).mp
    by_contra hn
    obtain ⟨u,hu,hsmall⟩ := hmin A ⟨a,contained a ma⟩ (Finset.card_lt_univ_of_notMem hn)
    have same : A.filter (G.Adj u) = univ.filter (G.Adj u) := by
      ext w
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun hw => ⟨closed u w hu hw,hw⟩⟩
    rw [same] at hsmall
    have hd : 2 ≤ (univ.filter (G.Adj u)).card := hdeg u
    exact (not_lt_of_ge hd) hsmall
  let P (z x : V) : Finset V := univ.filter fun v => R z v ∧ R v x
  have memP (z x v : V) : v ∈ P z x ↔ R z v ∧ R v x := by simp [P]
  have corridor (z x t : V) (hzx : R z x) (hxt : G.Adj x t)
      (htz : t = z ∨ G.Adj t z) :
      (insert t (P z x)).Nonempty ∧
      ∀ v ∈ insert t (P z x), 1 ≤ ((insert t (P z x)).filter (G.Adj v)).card := by
    constructor
    · exact ⟨t,mem_insert_self _ _⟩
    intro v hv
    apply card_pos.mpr
    by_cases hp : v ∈ P z x
    · by_cases hEq : v = x
      · subst v
        exact ⟨t,mem_filter.mpr ⟨mem_insert_self _ _,hxt⟩⟩
      obtain ⟨hzv,hvx⟩ := (memP z x v).mp hp
      rcases Relation.ReflTransGen.cases_head hvx with he | ⟨w,hvw,hwx⟩
      · exact False.elim (hEq he)
      · change G.Adj v w ∧ w ∉ tri at hvw
        exact ⟨w,mem_filter.mpr ⟨mem_insert_of_mem ((memP z x w).mpr
          ⟨tail hzv hvw,hwx⟩),hvw.1⟩⟩
    · have hvt : v = t := (mem_insert.mp hv).resolve_right hp
      subst v
      have hzP : z ∈ P z x := (memP z x z).mpr ⟨refl z,hzx⟩
      rcases htz with e | e
      · exact False.elim (hp (e.symm ▸ hzP))
      · exact ⟨z,mem_filter.mpr ⟨mem_insert_of_mem hzP,e⟩⟩
  have triDeg : ∀ v ∈ tri, 1 ≤ (tri.filter (G.Adj v)).card := by
    intro v hv
    apply card_pos.mpr
    simp only [tri,mem_insert,mem_singleton] at hv
    rcases hv with h | h | h
    · subst v; exact ⟨b,mem_filter.mpr ⟨mb,hab⟩⟩
    · subst v; exact ⟨c,mem_filter.mpr ⟨mc,hbc⟩⟩
    · subst v; exact ⟨a,mem_filter.mpr ⟨ma,hca⟩⟩
  have noBack (z x : V) (hz : z ∈ tri) (hxz : G.Adj x z) : ¬ R z x := by
    intro hzx
    obtain ⟨hs,ds⟩ := corridor z x z hzx hxz (.inl rfl)
    have hmany := hoverlap (insert z (P z x)) tri 1 1 hs ⟨z,hz⟩
      (by decide) (by decide) (by decide) ds triDeg
    have sub : ((insert z (P z x) : Finset V) : Set V) ∩ (tri : Set V) ⊆ {z} := by
      intro v hv
      have hs : v ∈ insert z (P z x) := hv.1
      have ht : v ∈ tri := hv.2
      rcases mem_insert.mp hs with eq | hP
      · exact eq
      · exact (intoTri ((memP z x v).mp hP).1 ht).symm
    have up := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at up
    omega
  obtain ⟨x,nxa,nxb,nxc,hxa,hxb,_⟩ := hspecial a b c hab hbc hca
  obtain ⟨y,nyb,nyc,nya,hyb,hyc,_⟩ := hspecial b c a hbc hca hab
  have hcx : R c x := by
    obtain ⟨z,hz,hzx⟩ := allReach x
    simp only [tri,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h
    · subst z; exact False.elim (noBack a x ma hxa hzx)
    · subst z; exact False.elim (noBack b x mb hxb hzx)
    · subst z; exact hzx
  have hay : R a y := by
    obtain ⟨z,hz,hzy⟩ := allReach y
    simp only [tri,mem_insert,mem_singleton] at hz
    rcases hz with h | h | h
    · subst z; exact hzy
    · subst z; exact False.elim (noBack b y mb hyb hzy)
    · subst z; exact False.elim (noBack c y mc hyc hzy)
  obtain ⟨hs,ds⟩ := corridor c x b hcx hxb (.inr hbc)
  obtain ⟨ht,dt⟩ := corridor a y c hay hyc (.inr hca)
  have hmany := hoverlap (insert b (P c x)) (insert c (P a y)) 1 1 hs ht
    (by decide) (by decide) (by decide) ds dt
  have sub : ((insert b (P c x) : Finset V) : Set V) ∩
      ((insert c (P a y) : Finset V) : Set V) ⊆ {c} := by
    intro v hv
    have hvS : v ∈ insert b (P c x) := hv.1
    have hvT : v ∈ insert c (P a y) := hv.2
    rcases mem_insert.mp hvT with eq | hT
    · exact eq
    have hav := ((memP a y v).mp hT).1
    rcases mem_insert.mp hvS with eq | hS
    · subst v
      exact False.elim (hab' (intoTri hav mb))
    · have hvx := ((memP c x v).mp hS).2
      exact False.elim (noBack a x ma hxa (trans hav hvx))
  have up := Set.ncard_le_ncard sub
  rw [Set.ncard_singleton] at up
  omega


#print axioms OMA.solution
