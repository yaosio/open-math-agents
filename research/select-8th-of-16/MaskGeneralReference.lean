import MaskReference
import LinearProjection
namespace SelectionProjection.Certificate
open Finset
def maskReverseRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  if hn : 0 < n then
    if R.reverse then decide (k < n) && maskRefCheck prior (dual P) (n-1-k) b (R.smallRef hn)
    else maskRefCheck prior P k b (R.smallRef hn)
  else false

theorem maskReverseRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : maskReverseRefCheck prior P k b R = true) : Hard P k b := by
  unfold maskReverseRefCheck at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact dual_sound h.1 (maskRefCheck_sound prior _ _ _ _ hp h.2)
    · exact maskRefCheck_sound prior _ _ _ _ hp h
  · contradiction

def maskGeneralRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n) (k b : ℕ)
    (R : GeneralRef) : Bool :=
  match R.cut with
  | none => maskReverseRefCheck prior P k b R
  | some C =>
    if hn : 0 < n then
      let K := C.unpack hn
      linearProjectionCheck P K k b R.charge &&
      maskReverseRefCheck prior (K.induced P) (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem maskGeneralRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {k b : ℕ} {R : GeneralRef} (hp : ∀ c ∈ prior, c.Sound)
    (h : maskGeneralRefCheck prior P k b R = true) : Hard P k b := by
  unfold maskGeneralRefCheck at h
  split at h
  · exact maskReverseRefCheck_sound hp h
  · split at h
    · simp only [Bool.and_eq_true] at h
      exact linearProjectionCheck_sound h.1 (maskReverseRefCheck_sound hp h.2)
    · contradiction



#print axioms maskGeneralRefCheck_sound
end SelectionProjection.Certificate
