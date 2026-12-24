import PackedRunTable
namespace SelectionProjection.Certificate.WideGeneral

/-- A run-length certificate is independent of record width and table
encoding. Leaf validity checks IDs, not the decoded contents. -/
def RunTable.idsValid (bound:ℕ):RunTable→Bool
  | .run i _=>decide (i<bound)
  | .join a b=>a.idsValid bound&&b.idsValid bound

def RunTable.packWith (f:ℕ→ℕ) (w:ℕ):RunTable→ℕ
  | .run i log=>repeatWord (f i) w log
  | .join a b=>a.packWith f w|||b.packWith f w<<<(w*a.size)

theorem RunTable.lookup_idsBound {R:RunTable} {bound j:ℕ}
    (h:R.idsValid bound=true) (hj:j<R.size):R.lookup j<bound := by
  induction R generalizing j with
  | run i log=>exact of_decide_eq_true h
  | join a b ihA ihB=>
    simp only [idsValid,Bool.and_eq_true] at h
    simp only [lookup]
    split
    · exact ihA h.1 (by assumption)
    · exact ihB h.2 (by have hh:=hj; simp only [size] at hh; omega)

theorem RunTable.packWith_bound {R:RunTable} {f:ℕ→ℕ} {w bound:ℕ}
    (hf:∀ i,i<bound→f i<2^w) (h:R.idsValid bound=true):
    R.packWith f w<2^(w*R.size) := by
  induction R with
  | run i log=>
    simp only [idsValid,decide_eq_true_eq] at h
    exact repeatWord_bound' (hf i h) log
  | join a b ihA ihB=>
    simp only [idsValid,Bool.and_eq_true] at h
    have ha:=ihA h.1;have hb:=ihB h.2
    simp only [packWith,size,Nat.mul_add]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]
      exact ha.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)).trans_eq (Nat.mul_comm _ _)

theorem RunTable.packWith_slice {R:RunTable} {f:ℕ→ℕ} {w bound j:ℕ}
    (hf:∀ i,i<bound→f i<2^w) (h:R.idsValid bound=true) (hj:j<R.size):
    laneSlice (R.packWith f w) w j=f (R.lookup j) := by
  induction R generalizing j with
  | run i log=>
    simp only [idsValid,decide_eq_true_eq] at h
    exact repeatWord_slice (hf i h) hj
  | join a b ihA ihB=>
    simp only [idsValid,Bool.and_eq_true] at h
    simp only [packWith,lookup]
    by_cases hi:j<a.size
    · rw [if_pos hi,join_slice_left hi]
      exact ihA h.1 hi
    · rw [if_neg hi]
      have he:j=a.size+(j-a.size):=by omega
      conv_lhs=>rw [he,join_slice_right (packWith_bound hf h.1)]
      exact ihB h.2 (by have hh:=hj;simp only [size] at hh;omega)

#print axioms RunTable.packWith_slice
end SelectionProjection.Certificate.WideGeneral
