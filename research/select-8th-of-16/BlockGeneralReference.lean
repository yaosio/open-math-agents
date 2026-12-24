import BlockProjectionCheck
import NatGeneralReference
namespace SelectionProjection.Certificate
open Finset

/-- A direct projection needs no topological order over all retained
keys. The block-local validator replaces only this expensive check. -/
def blockGeneralRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => natReverseRefCheckL lookup n P k b R
  | some C =>
    if hn : 0<n then
      let K := C.unpack hn
      blockProjectionCheck P K k b R.charge &&
      natReverseRefCheckL lookup C.m (rawInducedRows n C.m P C.embed)
        (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem blockGeneralRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : blockGeneralRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold blockGeneralRefCheckL at h
  split at h
  · exact natReverseRefCheckL_sound hp h
  · rename_i C he
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true] at h
      apply blockProjectionCheck_sound h.1
      rw [←rawInducedRows_eq P C hn]
      exact natReverseRefCheckL_sound hp h.2
    · contradiction
#print axioms blockGeneralRefCheckL_sound
end SelectionProjection.Certificate
