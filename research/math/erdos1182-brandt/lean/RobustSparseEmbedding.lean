import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R3
import RobustSparseScale

namespace BrandtSparse
open Finset SimpleGraph
open scoped Classical

/-- Tight induction case with a deletion allowance h; the combinatorial
list and movement arguments from the actual R3 module are unchanged. -/
theorem tight_robust {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph W) [DecidableRel G.Adj] (C : SimpleGraph V)
    [DecidableRel C.Adj] (I : Finset V) (n D d h : ℕ)
    (hd : ∀ y, C.degree y ≤ D) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y)
    (hpriv : 2 * Fintype.card V ≤ I.card * D + 3 * I.card)
    (hsize : Fintype.card V + h + 1 = 2*n) (hn : 0 < n)
    (big : 100*D ≤ n) (loss : 6*h ≤ D)
    (hD : D ≤ I.card) (ha : I.card < Fintype.card W) (hs : Fintype.card W ≤ n)
    (low : 2*n ≤ Fintype.card W + d*D + h)
    (high : G.edgeSet.ncard ≤ n + Fintype.card W + 1)
    (hmin : ∀ x, d ≤ G.degree x) (hlt : d < Fintype.card W) :
    G.IsContained Cᶜ := by
  let E := ∑ x, (G.degree x - d)
  have hE : Fintype.card W * d + E ≤ 2*n + 2*Fintype.card W + 2 := by
    have sum : (∑ x, G.degree x) = E + Fintype.card W * d := by
      calc
        _ = ∑ x, (G.degree x - d + d) := sum_congr rfl fun x _ => (Nat.sub_add_cancel (hmin x)).symm
        _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    rw [sum_degrees_eq_twice_card_edges] at sum
    rw [← G.coe_edgeFinset,Set.ncard_coe_finset] at high
    omega
  let q := (d+1)/2
  have pos : 0 < D := by
    by_contra! nh
    have hz : D = 0 := by omega
    rw [hz, mul_zero] at low
    omega
  have ic := card_compl_add_card I
  obtain ⟨hdq,hb,small⟩ := scale_robust pos big loss hs hD ha low hE hlt
    (show Iᶜ.card + I.card + h + 1 = 2*n by omega)
    (by rw [ic]; exact hpriv) (show q = (d+1)/2 from rfl)
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (show I.card ≤ (univ : Finset W).card by
    rw [card_univ]; omega)
  obtain ⟨f,L,fi,fm,hl,hlong⟩ := lists G C U I D d q E hd rfl hu (by omega)
    (by unfold q; omega) hdq hb
  have cu : Uᶜ.card = Fintype.card W - I.card := by rw [card_compl,hu]
  apply move G C U I D hd hi f fi fm L hl
  exact growth G U I D d E L (fun x hx y hy => (hl x hx y hy).1) rfl hu hlong (by
    rw [cu]; exact small)

/-- Robust sparse-host embedding. A triangle-free host may have h fewer
than 2*n-1 vertices, provided 6*h ≤ its max degree ≤ n/100.
The type-generic formulation applies directly to an induced remainder. -/
theorem embed_robust {n h : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    (hn : 0 < n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (ge : G.edgeSet.ncard ≤ 2*n+1) (C : SimpleGraph V) [DecidableRel C.Adj]
    (size : Fintype.card V+h+1 = 2*n) (hc : C.CliqueFree 3)
    (big : 100*C.maxDegree ≤ n) (loss : 6*h ≤ C.maxDegree) : G.IsContained Cᶜ := by
  let D := C.maxDegree
  have hpos : 0 < Fintype.card V := by omega
  let _ : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨I,hI⟩ := exists_isNIndepSet_indepNum (G := C)
  have hi (x) (hx : x ∈ I) (y) (hy : y ∈ I) : ¬ C.Adj x y :=
    fun e => hI.isIndepSet hx hy e.ne e
  have hm (A : Finset V) (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) : A.card ≤ I.card := by
    have independent : C.IsIndepSet ↑A := fun {_} hx {_} hy _ => hA _ hx _ hy
    rw [hI.card_eq]
    exact independent.card_le_indepNum
  have tri (x y z) (e : C.Adj x y) (f : C.Adj x z) : ¬ C.Adj y z :=
    fun g => hc _ (is3Clique_triple_iff.mpr ⟨e,f,g⟩)
  have bound : D ≤ I.card := by
    apply C.maxDegree_le_of_forall_degree_le
    intro x
    rw [← C.card_neighborFinset_eq_degree]
    exact hm _ (fun y hy z hz => tri x y z ((C.mem_neighborFinset x y).mp hy)
      ((C.mem_neighborFinset x z).mp hz))
  have hp := indep_bound C I D tri hi hm C.degree_le_maxDegree
  have all : ∀ s (X : Type) [Fintype X] (J : SimpleGraph X),
      Fintype.card X = s → s ≤ n → J.Connected → J.edgeSet.ncard ≤ n+s+1 →
      J.IsContained Cᶜ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro X _ J card le jc budget
      by_cases sm : Fintype.card X ≤ I.card
      · obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
          (show Fintype.card X ≤ Fintype.card ↥I by simpa using sm)
        let z : X ↪ V := ⟨fun x => (i x).val,fun _ _ e => i.injective (Subtype.ext e)⟩
        refine isContained_iff_exists_le_comap.mpr ⟨z,?_⟩
        intro x y e
        exact (compl_adj C (z x) (z y)).mpr ⟨z.injective.ne e.ne,hi _ (i x).property _ (i y).property⟩
      have sz : 0 < I.card := by
        by_contra! hz
        rw [show I.card = 0 by omega, zero_mul, mul_zero] at hp
        omega
      have _ : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x,_,hx⟩ := (univ : Finset X).exists_min_image (fun x => J.degree x) univ_nonempty
      by_cases room : Fintype.card X + J.degree x * D ≤ Fintype.card V
      · obtain ⟨y,e⟩ := jc.preconnected.exists_adj_of_nontrivial x
        obtain ⟨f,eq,inj,blue⟩ := fold_edge J Cᶜ jc e (by
          intro Y _ K kc s' b'
          exact ih (Fintype.card Y) (by omega) Y K rfl (by omega) kc (by omega))
        refine single J C e D ?_ f eq inj blue ?_
        · intro v
          simpa [← Set.ncard_coe_finset, ← C.card_neighborFinset_eq_degree] using
            (show C.degree v ≤ D from C.degree_le_maxDegree v)
        · have eqd : (J.neighborSet x).ncard = J.degree x := by
            rw [← card_neighborFinset_eq_degree]
            simp [← Set.ncard_coe_finset]
          rw [eqd]
          exact room
      exact tight_robust J C I n D (J.degree x) h C.degree_le_maxDegree hi hp size
        hn big loss bound (by omega) (by omega) (by omega) (by omega)
        (fun y => hx y (mem_univ _)) (degree_lt_card_verts x)
  exact all n (Fin n) G (Fintype.card_fin n) le_rfl gc (by omega)

/-- Deleting a set of exceptional vertices is safe whenever the induced
remainder meets the robust sparse bounds. No maximality hypothesis needed. -/
theorem embed_after_delete {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (gc : G.Connected) (ge : G.edgeSet.ncard ≤ 2*n+1)
    (C : SimpleGraph (Fin (2*n-1))) [DecidableRel C.Adj] (hc : C.CliqueFree 3)
    (S : Finset (Fin (2*n-1)))
    (big : 100*(C.induce (↑S : Set (Fin (2*n-1)))).maxDegree ≤ n)
    (loss : 6*Sᶜ.card ≤ (C.induce (↑S : Set (Fin (2*n-1)))).maxDegree) :
    G.IsContained Cᶜ := by
  classical
  let C' := C.induce (↑S : Set (Fin (2*n-1)))
  let e : ↥S ↪ Fin (2*n-1) := ⟨Subtype.val,Subtype.val_injective⟩
  have red : C'.IsContained C := isContained_iff_exists_le_comap.mpr ⟨e,fun _ _ h => h⟩
  have blue : (C'ᶜ).IsContained Cᶜ := isContained_iff_exists_le_comap.mpr ⟨e,by
    intro a b h
    obtain ⟨hne,hnr⟩ := (compl_adj C' a b).mp h
    exact (compl_adj C _ _).mpr ⟨fun eq => hne (Subtype.ext eq),hnr⟩⟩
  have hsize : Fintype.card ↥S+Sᶜ.card+1 = 2*n := by
    rw [Fintype.card_coe]
    have h := card_compl_add_card S
    rw [Fintype.card_fin] at h
    omega
  exact (embed_robust hn G gc ge C' hsize (hc.comap red) big loss).trans blue

end BrandtSparse

#print axioms BrandtSparse.embed_robust
#print axioms BrandtSparse.embed_after_delete
