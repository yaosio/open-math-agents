import BlockGeneralReference
namespace SelectionProjection.Certificate
open Finset

/-- Check a supplied projected row table once. The relation-inclusion
check then reads literal rows rather than repeatedly reconstructing the
same induced graph in kernel reduction. -/
def cachedBlockRefCheckL (lookup : ClaimLookup) (n : ℕ) (P Q : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => natReverseRefCheckL lookup n P k b R
  | some C =>
    if hn : 0<n then
      let K := C.unpack hn
      blockProjectionCheck P K k b R.charge &&
      allNat C.m (fun i => Q[i]! == (rawInducedRows n C.m P C.embed)[i]!) &&
      natReverseRefCheckL lookup C.m Q (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem cachedBlockRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P Q : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : cachedBlockRefCheckL lookup n P Q k b R = true) : Hard (decode n P) k b := by
  unfold cachedBlockRefCheckL at h
  split at h
  · exact natReverseRefCheckL_sound hp h
  · rename_i C he
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true,allNat_iff,beq_iff_eq] at h
      obtain ⟨⟨hv,hq⟩,hr⟩:=h
      apply blockProjectionCheck_sound hv
      have heq : decode C.m Q = (C.unpack hn).induced (decode n P) := by
        rw [←rawInducedRows_eq P C hn]
        funext i j
        unfold decode
        rw [hq i]
      rw [←heq]
      exact natReverseRefCheckL_sound hp hr
    · contradiction
#print axioms cachedBlockRefCheckL_sound
end SelectionProjection.Certificate
