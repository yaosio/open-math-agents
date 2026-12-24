import UnorderedClassFirst
namespace SelectionProjection.Certificate

structure ExtraCachedCut where
  data : CachedNatCut
  extra : Option GeneralRef
  deriving Inhabited

/-- The expensive lower reference of an extra-query cut is checked
once for all the comparison orbits that the cut can exclude. -/
def extraCachedCutCheck (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (S : ExtraCachedCut) : Bool :=
  cachedNatCutCheck n P k b S.data &&
  match S.extra with
  | none => true
  | some R =>
    natGeneralRefCheckL lookup S.data.spec.cut.m S.data.rows
      (k-(maskSet n S.data.spec.cut.d).card) (b-S.data.spec.charge-1) R

theorem extraCachedCutCheck_sound {lookup : ClaimLookup} {n : ℕ}
    {P : Array ℕ} {k b : ℕ} {S : ExtraCachedCut}
    (hp : LookupSound lookup) (h : extraCachedCutCheck lookup n P k b S = true) :
    cachedNatCutCheck n P k b S.data = true ∧
    (S.extra.isSome = true → Hard (decode S.data.spec.cut.m S.data.rows)
      (k-(maskSet n S.data.spec.cut.d).card) (b-S.data.spec.charge-1)) := by
  simp only [extraCachedCutCheck,Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  intro hs
  cases he : S.extra with
  | none => simp [he] at hs
  | some R =>
    have hh := h.2
    rw [he] at hh
    exact natGeneralRefCheckL_sound hp hh

#print axioms extraCachedCutCheck_sound
end SelectionProjection.Certificate
