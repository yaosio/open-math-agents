import NatReference
namespace SelectionProjection.Certificate
open Finset

def natReverseRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  if hn : 0<n then
    if R.reverse then decide (k<n) && natRefCheckL lookup n (rawTransposeRows n P) (n-1-k) b R
    else natRefCheckL lookup n P k b R
  else false

theorem natReverseRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : natReverseRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold natReverseRefCheckL at h
  split at h
  · rename_i hn
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      apply dual_sound h.1
      rw [←rawTransposeRows_eq P]
      exact natRefCheckL_sound hn hp h.2
    · exact natRefCheckL_sound hn hp h
  · contradiction

def natGeneralRefCheckL (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => natReverseRefCheckL lookup n P k b R
  | some C =>
    if hn : 0<n then
      let K := C.unpack hn
      linearProjectionCheck (decode n P) K k b R.charge &&
      natReverseRefCheckL lookup C.m (rawInducedRows n C.m P C.embed)
        (k-(maskSet n C.d).card) (b-R.charge) R
    else false

theorem natGeneralRefCheckL_sound {lookup : ClaimLookup} {n : ℕ} {P : Array ℕ}
    {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : natGeneralRefCheckL lookup n P k b R = true) : Hard (decode n P) k b := by
  unfold natGeneralRefCheckL at h
  split at h
  · exact natReverseRefCheckL_sound hp h
  · rename_i C he
    split at h
    · rename_i hn
      simp only [Bool.and_eq_true] at h
      apply linearProjectionCheck_sound h.1
      rw [←rawInducedRows_eq P C hn]
      exact natReverseRefCheckL_sound hp h.2
    · contradiction

def natBranchRefCheckL {n : ℕ} (lookup : ClaimLookup) (P : Array ℕ)
    (x y : Fin n) (k b : ℕ) (R : GeneralRef) : Bool :=
  match R.cut with
  | none => natReverseRefCheckL lookup n (rawSingleEdgeRows n P x.val y.val) k b R
  | some _ => natGeneralRefCheckL lookup n (rawAddEdgeRows n P x.val y.val) k b R

theorem natBranchRefCheckL_sound {n : ℕ} {lookup : ClaimLookup} {P : Array ℕ}
    {x y : Fin n} {k b : ℕ} {R : GeneralRef} (hp : LookupSound lookup)
    (h : natBranchRefCheckL lookup P x y k b R = true) : Hard (addEdge (decode n P) x y) k b := by
  unfold natBranchRefCheckL at h
  split at h
  · apply hardAddEdge_of_raw
    change Hard (fun i j => decode n P i j || (i == x && j == y)) k b
    rw [←rawSingleEdgeRows_eq P x y]
    exact natReverseRefCheckL_sound hp h
  · rw [←rawAddEdgeRows_eq P x y]
    exact natGeneralRefCheckL_sound hp h

#print axioms natGeneralRefCheckL_sound
#print axioms natBranchRefCheckL_sound
end SelectionProjection.Certificate
