import SparseProjection
namespace SelectionProjection.Certificate
open Finset

def sparseReverseRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  if hn : 0<n then
    if R.reverse then decide (k<n) && sparseRefCheckL lookup n (rawTransposeRows n P) (n-1-k) b R
    else sparseRefCheckL lookup n P k b R
  else false

theorem sparseReverseRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : sparseReverseRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold sparseReverseRefCheckL at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      apply dual_sound h.1
      rw [←rawTransposeRows_eq P]
      exact sparseRefCheckL_sound hn hp h.2
    · exact sparseRefCheckL_sound hn hp h
  · contradiction

def sparseGeneralRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => sparseReverseRefCheckL lookup n P k b R
  | some C =>
    if hn : 0<n then
      let K := C.unpack hn
      sparseProjectionCheck P K k b R.charge &&
      sparseReverseRefCheckL lookup C.m (rawInducedRows n C.m P C.embed)
        (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem sparseGeneralRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : sparseGeneralRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold sparseGeneralRefCheckL at h
  split at h
  · exact sparseReverseRefCheckL_sound hp h
  · rename_i C he
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true] at h
      apply linearProjectionCheck_sound (sparseProjectionCheck_valid h.1)
      rw [←rawInducedRows_eq P C hn]
      exact sparseReverseRefCheckL_sound hp h.2
    · contradiction

def sparseBranchRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (x y : Fin n) (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => sparseReverseRefCheckL lookup n (rawSingleEdgeRows n P x.val y.val) k b R
  | some _ => sparseGeneralRefCheckL lookup n (rawAddEdgeRows n P x.val y.val) k b R

theorem sparseBranchRefCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {x y : Fin n} {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : sparseBranchRefCheckL lookup P x y k b R = true) : Hard (addEdge (decode n P) x y) k b := by
  unfold sparseBranchRefCheckL at h
  split at h
  · apply hardAddEdge_of_raw
    change Hard (fun i j => decode n P i j || (i == x && j == y)) k b
    rw [←rawSingleEdgeRows_eq P x y]
    exact sparseReverseRefCheckL_sound hp h
  · rw [←rawAddEdgeRows_eq P x y]
    exact sparseGeneralRefCheckL_sound hp h

#print axioms sparseGeneralRefCheckL_sound
#print axioms sparseBranchRefCheckL_sound
end SelectionProjection.Certificate
