import CoverageLookupLedger
import CachedBlockReference
namespace SelectionProjection.Certificate.CachedBlockCoverageGeneral
open MaskGeneral
abbrev ExtraRule := CoverageGeneral.ExtraRule
def lookupStep (lookup : ClaimLookup) (c : PackedClaim) (R : ExtraRule) : Bool :=
  match R.rule with
  | .classFirst cuts reps cls picks choices =>
    if hn : 0<c.n then
      if c.b=0 then false else
      let cs := cuts.mapIdx fun i S => (⟨⟨S,R.projected[i]!⟩,R.extraRefs[i]!⟩ : ExtraCachedCut)
      maskCoverageFirstCheckL lookup c.rows c.k (c.b-1) cs
        (reps.map fun (i,j) => (pickFin hn i,pickFin hn j))
        (fun i => pickFin hn cls[i.val]!) picks[0]! (fun r => choices[r]!)
    else false
  | .reference r =>
    match R.projected[0]? with
    | none => blockGeneralRefCheckL lookup c.n c.rows c.k c.b r
    | some Q => cachedBlockRefCheckL lookup c.n c.rows Q c.k c.b r
  | r => NatGeneral.lookupStep lookup c r

theorem lookupStep_sound (lookup : ClaimLookup) (c : PackedClaim) (R : ExtraRule)
    (hp : LookupSound lookup) (h : lookupStep lookup c R = true) : c.Sound := by
  cases R with
  | mk rule cache extraRefs =>
    cases rule <;> simp only [lookupStep] at h
    all_goals try exact NatGeneral.lookupStep_sound lookup c _ hp h
    case reference r =>
      split at h
      · exact blockGeneralRefCheckL_sound hp h
      · exact cachedBlockRefCheckL_sound hp h
    case classFirst cuts reps cls picks choices =>
      by_cases hn : 0<c.n
      · simp only [dif_pos hn] at h
        split at h
        · contradiction
        · have hh := maskCoverageFirstCheckL_sound hp h
          have he : c.b-1+1=c.b := by omega
          unfold PackedClaim.Sound
          simpa only [he] using hh
      · simp [hn] at h

def checkAt (C : ClaimLookup) (R : ℕ → Option ExtraRule) (i : ℕ) : Bool :=
  match C i,R i with
  | some c,some r => lookupStep (fun j => if j<i then C j else none) c r
  | _,_ => false

/-- A checked reference never refers to the current or a later row.
Strong induction supplies all prior claims, with no numerical oracle. -/
theorem checkAt_sound (C : ClaimLookup) (R : ℕ → Option ExtraRule) (N : ℕ)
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
theorem rangeGlue {p : ℕ → Bool} {s m n : ℕ}
    (a : (List.range' s m).all p = true)
    (b : (List.range' (s+m) n).all p = true) :
    (List.range' s (m+n)).all p = true := by
  rw [←List.range'_append,List.all_append,a,Nat.one_mul,b]
  rfl

theorem checkRange_sound (C : ClaimLookup) (R : ℕ → Option ExtraRule) (N : ℕ)
    (h : (List.range' 0 N).all (checkAt C R) = true) :
    ∀ i<N,∀ c,C i=some c → c.Sound := by
  apply checkAt_sound C R N
  intro i hi
  exact List.all_eq_true.mp h i (by simp [List.mem_range',hi])


#print axioms checkRange_sound
end SelectionProjection.Certificate.CachedBlockCoverageGeneral
