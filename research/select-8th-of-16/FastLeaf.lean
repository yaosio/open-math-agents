import FastBool
namespace SelectionProjection.Certificate
open Finset

def predCount {n : ℕ} (P : Matrix n) (e : Fin n) : ℕ :=
  countFin n fun i => P i e

def leafNoCheck {n : ℕ} (P : Matrix n) (k : ℕ) : Bool :=
  isPoset P && allFin n fun e =>
    !(decide (predCount P e = k) &&
      allFin n (fun i => (i == e) || P i e || P e i))

theorem leafNoCheck_sound {n : ℕ} {P : Matrix n} {k b : ℕ}
    (h : leafNoCheck P k = true) :
    ∀ e : Fin n, ¬ selectsWithin (.leaf e) (rel P) k b := by
  classical
  simp only [leafNoCheck,Bool.and_eq_true,allFin_iff,Bool.not_eq_true'] at h
  obtain ⟨hi,ht⟩ := isPoset_sound h.1
  intro e hs
  have hc : LB.Correct (spo P hi ht) (k+1) (.leaf e) := by
    intro v hv
    have hh := (hs v hv.1 hv.2).1
    simp only [LB.CTree.eval,Nat.add_sub_cancel]
    change (Finset.univ.filter fun u : Fin n => v u < v e).card = k at hh ⊢
    convert hh using 1
  obtain ⟨hcomp,hcnt⟩ := LB.solved_of_correct_leaf hc
  have hh : predCount P e = k := by
    rw [predCount,countFin_eq]
    simp only [Nat.add_sub_cancel] at hcnt
    convert hcnt using 2
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hcmp : allFin n (fun i => (i == e) || P i e || P e i) = true := by
    apply allFin_iff.mpr
    intro i
    by_cases he : i=e
    · simp [he]
    · rcases hcomp i he with hp|hp
      · change P i e = true at hp
        simp [hp]
      · change P e i = true at hp
        simp [hp]
  have hbad := h.2 e
  simp [hh,hcmp] at hbad

theorem zero_hard {n : ℕ} {P : Matrix n} {k : ℕ}
    (h : leafNoCheck P k = true) : Hard P k 0 := by
  have hp := h
  simp only [leafNoCheck,Bool.and_eq_true] at hp
  obtain ⟨hi,ht⟩ := isPoset_sound hp.1
  rintro ⟨t,hs⟩
  cases t with
  | leaf e => exact leafNoCheck_sound h e hs
  | cmp a b t1 t2 =>
    obtain ⟨v,hv⟩ := LB.exists_linExt (spo P hi ht)
    have hc := (hs v hv.1 hv.2).2
    simp [SelectionProjection.Tree.trace] at hc

#print axioms leafNoCheck_sound
#print axioms zero_hard
end SelectionProjection.Certificate
