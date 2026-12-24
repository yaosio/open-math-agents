import MatchingOpening
import FastReference
namespace SelectionProjection.Certificate

def edgeRel {n : ℕ} (pairs : List (Fin n × Fin n)) (i j : Fin n) : Prop :=
  (i,j) ∈ pairs

def disjointPairCheck {n : ℕ} : List (Fin n × Fin n) → Bool
  | [] => true
  | (i,j)::xs =>
    !(i == j) && xs.all (fun p => !(i == p.1 || i == p.2 || j == p.1 || j == p.2)) &&
    disjointPairCheck xs

theorem disjointPairCheck_sound {n : ℕ} {pairs : List (Fin n × Fin n)}
    (h : disjointPairCheck pairs = true) :
    MatchingPrefix (edgeRel pairs) pairs.length := by
  induction pairs with
  | nil =>
    have he : edgeRel ([] : List (Fin n × Fin n)) = fun _ _ => False := by
      funext i j; exact propext (by simp [edgeRel])
    rw [he]
    exact MatchingPrefix.nil
  | cons p rest ih =>
    rcases p with ⟨i,j⟩
    simp only [disjointPairCheck,Bool.and_eq_true,Bool.not_eq_true',
      List.all_eq_true,beq_eq_false_iff_ne] at h
    obtain ⟨⟨hne,hsep⟩,hr⟩ := h
    have hi : ∀ a, ¬ edgeRel rest i a ∧ ¬ edgeRel rest a i := by
      intro a
      constructor <;> intro ha
      · have hh := hsep (i,a) ha
        simp at hh
      · have hh := hsep (a,i) ha
        simp at hh
    have hj : ∀ a, ¬ edgeRel rest j a ∧ ¬ edgeRel rest a j := by
      intro a
      constructor <;> intro ha
      · have hh := hsep (j,a) ha
        simp at hh
      · have hh := hsep (a,j) ha
        simp at hh
    have hrel : edgeRel ((i,j)::rest) = leftBranch (edgeRel rest) i j := by
      funext x y
      apply propext
      simp [edgeRel,leftBranch,or_comm]
    rw [hrel]
    exact MatchingPrefix.pair (ih hr) i j hne hi hj

def matchingCheck {n : ℕ} (P : Matrix n) (pairs : List (Fin n × Fin n)) : Bool :=
  disjointPairCheck pairs &&
  allFin n (fun i => allFin n (fun j => !P i j || decide ((i,j) ∈ pairs)))

theorem matchingCheck_sound {n : ℕ} {P : Matrix n} {pairs : List (Fin n × Fin n)}
    {k b : ℕ} (h : matchingCheck P pairs = true)
    (ha : Hard (fun _ _ : Fin n => false) k (b+pairs.length)) : Hard P k b := by
  simp only [matchingCheck,Bool.and_eq_true,allFin_iff] at h
  apply noSelection_weaken (Q:=edgeRel pairs)
  · intro i j hp
    have hh := h.2 i j
    simpa [rel,edgeRel,show P i j = true from hp] using hh
  · apply matching_prefix_hard (disjointPairCheck_sound h.1) k b
    apply noSelection_weaken (Q:=rel (fun _ _ : Fin n => false)) _ ha
    simp [rel]

#print axioms matchingCheck_sound
end SelectionProjection.Certificate
