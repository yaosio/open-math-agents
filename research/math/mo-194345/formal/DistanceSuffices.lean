import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace OddTripleCut

variable {R C : Type*} [Fintype C]

def dist (A : R → C → Bool) (i j : R) : ℕ :=
  ∑ k : C, if A i k != A j k then 1 else 0

def crossOdd (A : R → C → Bool) (edge : Bool) (i j : R) : ℕ :=
  ∑ k : C, if Bool.xor edge (Bool.xor (A i k) (A j k)) then 1 else 0

theorem crossOdd_eq (A : R → C → Bool) (edge : Bool) (i j : R) :
    crossOdd A edge i j = if edge then Fintype.card C - dist A i j else dist A i j := by
  classical
  cases edge
  · simp only [crossOdd, dist, Bool.false_eq_true, if_false]
    apply Finset.sum_congr rfl
    intro k _
    generalize A i k = x, A j k = y
    cases x <;> cases y <;> decide
  · have h : crossOdd A true i j + dist A i j = Fintype.card C := by
      unfold crossOdd dist
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _k : C, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro k _
          generalize A i k = x, A j k = y
          cases x <;> cases y <;> decide
        _ = Fintype.card C := by simp
    simp only [if_true]
    omega

variable {C' : Type*} [Fintype C']

/-- Two cuts with equal pairwise distances have identical contributions for every
choice of the internal graph, even if their columns are not switch-isomorphic. -/
theorem same_crossOdd (A : R → C → Bool) (B : R → C' → Bool)
    (hc : Fintype.card C = Fintype.card C')
    (hd : ∀ i j, dist A i j = dist B i j) (edge : Bool) (i j : R) :
    crossOdd A edge i j = crossOdd B edge i j := by
  rw [crossOdd_eq, crossOdd_eq, hc, hd]

/-- Complementing any subset of columns preserves the compressed cut state. -/
theorem switch_dist (A : R → C → Bool) (f : C → Bool) (i j : R) :
    dist (fun r c => Bool.xor (A r c) (f c)) i j = dist A i j := by
  unfold dist
  apply Finset.sum_congr rfl
  intro k _
  have aux : ∀ x y z : Bool, ((Bool.xor x z) != (Bool.xor y z)) = (x != y) := by
    decide
  rw [show (fun r c => Bool.xor (A r c) (f c)) i k = Bool.xor (A i k) (f k) from rfl,
      show (fun r c => Bool.xor (A r c) (f c)) j k = Bool.xor (A j k) (f k) from rfl, aux]

/-- Adjoining a column adds its cut metric to the old metric. -/
theorem add_column (A : R → C → Bool) (f : R → Bool) (i j : R) :
    dist (fun r c : _ => Option.elim c (f r) (A r)) i j =
      dist A i j + (if f i != f j then 1 else 0) := by
  classical
  unfold dist
  rw [Fintype.sum_option]
  simp [Nat.add_comm]

/-- Complementing the internal edge reverses oddness across every future vertex. -/
theorem opposite_crossOdd (A : R → C → Bool) (edge : Bool) (i j : R) :
    crossOdd A edge i j + crossOdd A (!edge) i j = Fintype.card C := by
  have h : dist A i j ≤ Fintype.card C := by
    unfold dist
    calc
      _ ≤ ∑ _k : C, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro k _
        split <;> omega
      _ = _ := by simp
  rw [crossOdd_eq, crossOdd_eq]
  cases edge <;> simp <;> omega

/-- Cross contribution parity affects storage, not mathematical count. -/
theorem crossOdd_mod2 (A : R → C → Bool) (edge : Bool) (i j : R) :
    crossOdd A edge i j % 2 = (dist A i j + (if edge then Fintype.card C else 0)) % 2 := by
  have h := opposite_crossOdd A false i j
  have hd : dist A i j ≤ Fintype.card C := by
    rw [crossOdd_eq] at h
    simp at h
    omega
  rw [crossOdd_eq]
  cases edge <;> simp <;> omega

section Histogram
variable {I X : Type*} [Fintype I] [Fintype X]

/-- All internal graph choices are retained. The distance statistic concerns
only mixed triples, not the number of edges already chosen internally. -/
def cutScore (left right : I → R) (edge : X → I → Bool) (internal : X → ℕ)
    (A : R → C → Bool) (x : X) : ℕ :=
  internal x + ∑ p : I, crossOdd A (edge x p) (left p) (right p)

noncomputable def cutHistogram (left right : I → R) (edge : X → I → Bool)
    (internal edgeCount : X → ℕ) (A : R → C → Bool) (e t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : X => edgeCount x = e ∧
    cutScore left right edge internal A x = t).card

/-- Full bivariate histogram equality, for any choices of the internal graph. -/
theorem same_histogram (A : R → C → Bool) (B : R → C' → Bool)
    (hc : Fintype.card C = Fintype.card C')
    (hd : ∀ i j, dist A i j = dist B i j)
    (left right : I → R) (edge : X → I → Bool)
    (internal edgeCount : X → ℕ) (e t : ℕ) :
    cutHistogram left right edge internal edgeCount A e t =
      cutHistogram left right edge internal edgeCount B e t := by
  classical
  have h (x : X) : cutScore left right edge internal A x =
      cutScore left right edge internal B x := by
    unfold cutScore
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    exact same_crossOdd A B hc hd (edge x p) (left p) (right p)
  unfold cutHistogram
  congr 1
  ext x
  simp [h x]

end Histogram

/-- A nontrivial compression: singleton cuts versus the three balanced cuts
and a zero column. Both metrics have distance 2 between every distinct row. -/
def sampleA (i j : Fin 4) : Bool := decide (i = j)
def sampleB (i j : Fin 4) : Bool :=
  if j.val = 0 then false else if j.val = 1 then decide (2 ≤ i.val)
  else if j.val = 2 then decide (i.val % 2 = 1) else decide (i.val = 1 ∨ i.val = 2)

theorem sample_same_metric : ∀ i j : Fin 4, dist sampleA i j = dist sampleB i j := by
  decide

def columnWeight (A : Fin 4 → Fin 4 → Bool) (j : Fin 4) : ℕ :=
  ∑ i : Fin 4, if A i j then 1 else 0

theorem sample_not_switchisomorphic :
    (∀ j, min (columnWeight sampleA j) (4 - columnWeight sampleA j) = 1) ∧
      (∃ j, min (columnWeight sampleB j) (4 - columnWeight sampleB j) = 0) := by
  decide

end OddTripleCut
#print axioms OddTripleCut.crossOdd_eq
#print axioms OddTripleCut.same_crossOdd
#print axioms OddTripleCut.switch_dist
#print axioms OddTripleCut.add_column

#print axioms OddTripleCut.opposite_crossOdd
#print axioms OddTripleCut.crossOdd_mod2
#print axioms OddTripleCut.same_histogram
#print axioms OddTripleCut.sample_same_metric
#print axioms OddTripleCut.sample_not_switchisomorphic
