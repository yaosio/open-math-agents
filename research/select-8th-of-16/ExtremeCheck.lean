import FastBool
import WeightedRankTwoPoset
import RankDual
namespace SelectionProjection.Certificate
open Finset

instance {n : ℕ} (P : Matrix n) : DecidableRel (rel P) := fun i j =>
  inferInstanceAs (Decidable (P i j = true))

def rootsB {n : ℕ} (P : Matrix n) : Finset (Fin n) :=
  univ.filter fun i => allFin n (fun j => !P j i)

def childB {n : ℕ} (P : Matrix n) (r : Fin n) : Finset (Fin n) :=
  univ.filter fun i => allFin n (fun j => P j i == (j == r))

theorem rootsB_eq {n : ℕ} (P : Matrix n) :
    rootsB P = WeightedRankTwo.rootSet (rel P) := by
  ext i
  rw [WeightedRankTwo.root_mem]
  simp [rootsB, allFin_iff, WeightedRankTwo.pred_mem, rel, Finset.eq_empty_iff_forall_notMem]

theorem childB_eq {n : ℕ} (P : Matrix n) (r : Fin n) :
    childB P r = WeightedRankTwo.childSet (rel P) r := by
  ext i
  rw [WeightedRankTwo.child_mem]
  simp only [childB, mem_filter, mem_univ, true_and, allFin_iff, beq_iff_eq]
  constructor
  · intro h
    ext j
    rw [WeightedRankTwo.pred_mem]
    simp [rel,h j]
  · intro h j
    have he := Finset.ext_iff.mp h j
    rw [WeightedRankTwo.pred_mem] at he
    simp only [rel,mem_singleton] at he
    by_cases hj : j = r
    · have hval := he.mpr hj
      simpa [hj] using hval
    · cases hv : P j i <;> simp_all

def rankTwoCheck {n : ℕ} (P : Matrix n) (b : ℕ) : Bool :=
  isPoset P && decide (2 ≤ n) &&
  decide (2^(rootsB P).card * (∑ r ∈ rootsB P, 2^((childB P r).card)) > 2^(b+2))

theorem rankTwoCheck_sound {n : ℕ} {P : Matrix n} {b : ℕ}
    (h : rankTwoCheck P b = true) : Hard P 1 b := by
  simp only [rankTwoCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hn⟩,hm⟩ := h
  obtain ⟨hi,ht⟩ := isPoset_sound hp
  rintro ⟨t,hs⟩
  have hc : WeightedRankTwo.rankOneCorrect t (rel P) := fun v hv hP => (hs v hv hP).1
  have hb := WeightedRankTwo.weighted_second_lower t (rel P) ht
    (fun i he => by simp [rel, hi i] at he) (fun _ => 0) b hc
    (fun v hv hP r _ => by simpa using (hs v hv hP).2)
  unfold WeightedRankTwo.measure WeightedRankTwo.pot WeightedRankTwo.posetBank WeightedRankTwo.term at hb
  simp only [Nat.add_zero, ←rootsB_eq, ←childB_eq] at hb
  exact (not_lt_of_ge hb) hm

def dual {n : ℕ} (P : Matrix n) : Matrix n := fun i j => P j i

theorem dual_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    (hk : k < n) (h : Hard (dual P) (n-1-k) b) : Hard P k b := by
  intro hp
  exact h ((rank_dual_iff (rel P) k b hk).mp hp)

#print axioms rankTwoCheck_sound
#print axioms dual_sound
end SelectionProjection.Certificate
