import ChunkedFast
namespace ChunkedRange

def checkRange (f:Nat→Bool) (s:Nat):Nat→Bool
  | 0=>true
  | n+1 => (f s) && checkRange f (s+1) n

theorem checkRange_sound (f:Nat→Bool) (s n:Nat) (h:checkRange f s n=true):
  ∀ i:Fin n,f (s+i.val)=true := by
  induction n generalizing s with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [checkRange,Bool.and_eq_true] at h
    intro i
    by_cases H:i.val=0
    · simpa [H] using h.1
    · have hi:=i.isLt
      have J:=ih (s+1) h.2 ⟨i.val-1,by omega⟩
      change f (s+1+(i.val-1))=true at J
      rwa [show s+1+(i.val-1)=s+i.val by omega] at J

theorem checkRange_split (f:Nat→Bool) (s a b:Nat)
    (A:checkRange f s a=true) (B:checkRange f (s+a) b=true):
    checkRange f s (a+b)=true := by
  induction a generalizing s with
  | zero => simpa using B
  | succ a ih =>
    rw [Nat.succ_add,checkRange]
    simp only [checkRange,Bool.and_eq_true] at A ⊢
    refine ⟨A.1,ih (s+1) A.2 ?_⟩
    convert B using 2 <;> omega

end ChunkedRange
#print axioms ChunkedRange.checkRange_sound
