import GlobalParentBatch
namespace SelectionProjection.Certificate.WideGeneral

def RunTable.firstID : RunTable→ℕ
  | .run i _=>i
  | .join a _=>a.firstID

def RunTable.lastID : RunTable→ℕ
  | .run i _=>i
  | .join _ b=>b.lastID

def RunTable.idMask : RunTable→ℕ
  | .run i _=>1<<<i
  | .join a b=>a.idMask|||b.idMask

/-- Start of a maximal contiguous run of the same parent. Adjacent
power-of-two descriptor leaves with identical ID are coalesced
logically, without padding or supplying a separate start mask. -/
def RunTable.starts : RunTable→ℕ
  | .run _ _=>1
  | .join a b=>a.starts|||((if a.lastID=b.firstID then b.starts^^^1 else b.starts)<<<a.size)

theorem RunTable.size_pos (R:RunTable):0<R.size := by
  induction R with
  | run i k=>exact Nat.two_pow_pos k
  | join a b ha hb=>simp only [size];omega

theorem RunTable.first_lookup (R:RunTable):R.lookup 0=R.firstID := by
  induction R with
  | run=>rfl
  | join a b ha hb=>simp [lookup,firstID,a.size_pos,ha]

theorem RunTable.firstID_mem (R:RunTable):R.idMask.testBit R.firstID=true := by
  induction R with
  | run i k=>simp [idMask,firstID,Nat.testBit_shiftLeft]
  | join a b ha hb=>simp [idMask,firstID,Nat.testBit_or,ha]

theorem RunTable.lastID_mem (R:RunTable):R.idMask.testBit R.lastID=true := by
  induction R with
  | run i k=>simp [idMask,lastID,Nat.testBit_shiftLeft]
  | join a b ha hb=>simp [idMask,lastID,Nat.testBit_or,hb]

theorem RunTable.starts_bound (R:RunTable):R.starts<2^R.size := by
  induction R with
  | run i k=>
    have h:0<2^k:=Nat.two_pow_pos _
    simp only [starts,size]
    exact (Nat.pow_lt_pow_right (by decide:1<2) h)
  | join a b ha hb=>
    simp only [starts,size]
    have h2:(if a.lastID=b.firstID then b.starts^^^1 else b.starts)<2^b.size:=by
      split
      · exact Nat.xor_lt_two_pow hb (Nat.pow_lt_pow_right (by decide) b.size_pos)
      · exact hb
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]
      exact ha.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact (Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)).trans_eq (Nat.mul_comm _ _)

theorem RunTable.start_exists {R:RunTable} {id:ℕ}
    (h:R.idMask.testBit id=true):
    ∃ l,l<R.size ∧ R.lookup l=id ∧ R.starts.testBit l=true := by
  induction R with
  | run i k=>
    rw [idMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
    have he:id=i:=by omega
    exact ⟨0,Nat.two_pow_pos _,he.symm,by simp [starts]⟩
  | join a b ihA ihB=>
    simp only [idMask,Nat.testBit_or,Bool.or_eq_true] at h
    have haCase (ha:a.idMask.testBit id=true):
        ∃ l,l<(RunTable.join a b).size ∧ (RunTable.join a b).lookup l=id ∧
          (RunTable.join a b).starts.testBit l=true := by
      obtain ⟨l,hl,he,hs⟩:=ihA ha
      refine ⟨l,by simp only [size];omega,?_,?_⟩
      · simp [lookup,hl,he]
      · simp [starts,Nat.testBit_or,hs]
    rcases h with ha|hb
    · exact haCase ha
    · by_cases ha:a.idMask.testBit id=true
      · exact haCase ha
      obtain ⟨l,hl,he,hs⟩:=ihB hb
      have hbound:l+a.size<(RunTable.join a b).size:=by simp only [size];omega
      refine ⟨l+a.size,hbound,?_,?_⟩
      · simp [lookup,show ¬l+a.size<a.size by omega,show l+a.size-a.size=l by omega,he]
      · have hf:(if a.lastID=b.firstID then b.starts^^^1 else b.starts).testBit l=true:=by
          by_cases hEq:a.lastID=b.firstID
          · have hl0:l≠0:=by
              intro hzero
              subst l
              rw [b.first_lookup] at he
              have hmid:a.lastID=id:=hEq.trans he
              exact ha (hmid ▸ a.lastID_mem)
            have hz:(1:ℕ).testBit l=false:=by
              apply Nat.testBit_lt_two_pow
              have h : 0<l:=by omega
              exact Nat.pow_lt_pow_right (by decide) h
            simp [hEq,Nat.testBit_xor,hs,hz]
          · simp [hEq,hs]
        simp [starts,Nat.testBit_or,Nat.testBit_shiftLeft,show a.size≤l+a.size by omega,
          show l+a.size-a.size=l by omega,hf]

#print axioms RunTable.start_exists
end SelectionProjection.Certificate.WideGeneral
