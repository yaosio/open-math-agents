import RawBranch
import MaskGeneralReference
namespace SelectionProjection.Certificate
def maskBranchRefCheck {n : ℕ} (prior : Array PackedClaim) (P : Matrix n)
    (x y : Fin n) (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => maskReverseRefCheck prior (rawEdge P x y) k b R
  | some _ => maskGeneralRefCheck prior (addEdge P x y) k b R

theorem maskBranchRefCheck_sound {n : ℕ} {prior : Array PackedClaim} {P : Matrix n}
    {x y : Fin n} {k b : ℕ} {R : GeneralRef}
    (hp : ∀ q ∈ prior, q.Sound)
    (h : maskBranchRefCheck prior P x y k b R = true) : Hard (addEdge P x y) k b := by
  unfold maskBranchRefCheck at h
  split at h
  · exact hardAddEdge_of_raw (maskReverseRefCheck_sound hp h)
  · exact maskGeneralRefCheck_sound hp h

#print axioms maskBranchRefCheck_sound
end SelectionProjection.Certificate
