import NatClassFirst
import LookupLedger
namespace SelectionProjection.Certificate.NatGeneral
open MaskGeneral

def lookupStep (lookup : ClaimLookup) (c : PackedClaim) (r : Rule) : Bool :=
  if hn : 0 < c.n then
    let P := decode c.n c.rows
    match r with
    | .key mask e => fastKeyCheck P c.k c.b mask (pickFin hn e)
    | .wordKey pred mask e =>
      wordKeyCheck P (fun i => pred[i.val]!) (fun i => c.rows[i.val]!) c.k c.b mask (pickFin hn e)
    | .phi pred lo hi =>
      fastWordPhiCheck P (fun i => pred[i.val]!) (fun i => c.rows[i.val]!) c.k c.b lo hi
    | .reference R => natGeneralRefCheckL lookup c.n c.rows c.k c.b R
    | .classFirst cuts reps cls picks choices =>
      if c.b = 0 then false else
      natClassFirstCheckL lookup c.rows c.k (c.b-1) cuts
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i => pickFin hn cls[i.val]!) (fun i j => picks[i.val*c.n+j.val]!) (fun r => choices[r]!)
    | .opening R data => packedOpeningCheckL lookup P c.k c.b R data
    | .rankTwo => decide (c.k = 1) && rankTwoCheck P c.b
    | .zero => decide (c.b = 0) && leafNoCheck P c.k
    | _ => false
  else false

theorem lookupStep_sound (lookup : ClaimLookup) (c : PackedClaim) (r : Rule)
    (hp : LookupSound lookup) (h : lookupStep lookup c r = true) : c.Sound := by
  by_cases hn : 0 < c.n
  · unfold PackedClaim.Sound
    cases r <;> simp only [lookupStep,dif_pos hn] at h
    case key mask e => exact fastKeyCheck_sound h
    case wordKey pred mask e => exact wordKeyCheck_sound h
    case phi pred lo hi => exact fastWordPhiCheck_sound h
    case reference R => exact natGeneralRefCheckL_sound hp h
    case classFirst cuts reps cls picks choices =>
      split at h
      · contradiction
      · have hh := natClassFirstCheckL_sound hp h
        have he : c.b-1+1 = c.b := by omega
        simpa only [he] using hh
    case opening R data => exact packedOpeningCheckL_sound hp h
    case rankTwo =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact rankTwoCheck_sound h.2
    case zero =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [h.1]
      exact zero_hard h.2
    all_goals contradiction
  · simp [lookupStep,hn] at h

def checkAt (C : ClaimLookup) (R : ℕ → Option Rule) (i : ℕ) : Bool :=
  match C i,R i with
  | some c,some r => lookupStep (fun j => if j<i then C j else none) c r
  | _,_ => false

/-- A checked reference never refers to the current or a later row.
Strong induction supplies all prior claims, with no numerical oracle. -/
theorem checkAt_sound (C : ClaimLookup) (R : ℕ → Option Rule) (N : ℕ)
    (h : ∀ i < N, checkAt C R i = true) :
    ∀ i < N, ∀ c, C i = some c → c.Sound := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi c hc
    have hh := h i hi
    unfold checkAt at hh
    rw [hc] at hh
    cases hr : R i with
    | none => simp [hr] at hh
    | some r =>
      simp only [hr] at hh
      apply lookupStep_sound _ c r _ hh
      intro j d hd
      by_cases hj : j<i
      · exact ih j hj (hj.trans hi) d (by simpa [hj] using hd)
      · simp [hj] at hd

/-- Fixed-width three-level tables keep kernel list traversal bounded.
No flattening or trusted table invariant is necessary: the checker
uses exactly this lookup and rejects absent entries. -/
def lookup3 {α : Type} (width : ℕ) (parts : List (List (List α))) (i : ℕ) : Option α := do
  let block ← parts[i/(width*width)]?
  let row ← block[(i/width)%width]?
  row[i%width]?

theorem rangeGlue {p : ℕ → Bool} {s m n : ℕ}
    (a : (List.range' s m).all p = true)
    (b : (List.range' (s+m) n).all p = true) :
    (List.range' s (m+n)).all p = true := by
  rw [←List.range'_append,List.all_append,a,Nat.one_mul,b]
  rfl

theorem checkRange_sound (C : ClaimLookup) (R : ℕ → Option Rule) (N : ℕ)
    (h : (List.range' 0 N).all (checkAt C R) = true) :
    ∀ i<N,∀ c,C i=some c → c.Sound := by
  apply checkAt_sound C R N
  intro i hi
  exact List.all_eq_true.mp h i (by simp [List.mem_range',hi])

#print axioms checkRange_sound
end SelectionProjection.Certificate.NatGeneral
