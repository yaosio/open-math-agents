import WordReference
import LinearProjection
namespace SelectionProjection.Certificate
open Finset
def wordReverseRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  if hn : 0 < n then
    if R.reverse then decide (k < n) && wordRefCheck prior (dual P) (n-1-k) b (R.smallRef hn)
    else wordRefCheck prior P k b (R.smallRef hn)
  else false

theorem wordReverseRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : wordReverseRefCheck prior P k b R = true) : Hard P k b := by
  unfold wordReverseRefCheck at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact dual_sound h.1 (wordRefCheck_sound prior _ _ _ _ hp h.2)
    · exact wordRefCheck_sound prior _ _ _ _ hp h
  · contradiction

def wordGeneralRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => wordReverseRefCheck prior P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      linearProjectionCheck P K k b R.charge &&
      wordReverseRefCheck prior (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem wordGeneralRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : wordGeneralRefCheck prior P k b R = true) : Hard P k b := by
  unfold wordGeneralRefCheck at h
  split at h
  · exact wordReverseRefCheck_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact linearProjectionCheck_sound h.1 (wordReverseRefCheck_sound hp h.2)
    · contradiction



#print axioms wordGeneralRefCheck_sound
end SelectionProjection.Certificate
