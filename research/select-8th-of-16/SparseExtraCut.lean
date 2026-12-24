import ExtraCachedCut
import SparseGeneralReference
import SparseCachedCut
namespace SelectionProjection.Certificate
/-- The expensive lower reference of an extra-query cut is checked
once for all the comparison orbits that the cut can exclude. -/
def sparseExtraCachedCutCheck (lookup : ClaimLookup) (n : ℕ) (P : Array ℕ)
    (k b : ℕ) (S : ExtraCachedCut) : Bool :=
  sparseCachedNatCutCheck n P k b S.data &&
  match S.extra with
  | none => true
  | some R =>
    sparseGeneralRefCheckL lookup S.data.spec.cut.m S.data.rows
      (k-(maskSet n S.data.spec.cut.d).card) (b-S.data.spec.charge-1) R

theorem sparseExtraCachedCutCheck_sound {lookup : ClaimLookup} {n : ℕ}
    {P : Array ℕ} {k b : ℕ} {S : ExtraCachedCut}
    (hp : LookupSound lookup) (h : sparseExtraCachedCutCheck lookup n P k b S = true) :
    cachedNatCutCheck n P k b S.data = true ∧
    (S.extra.isSome = true → Hard (decode S.data.spec.cut.m S.data.rows)
      (k-(maskSet n S.data.spec.cut.d).card) (b-S.data.spec.charge-1)) := by
  simp only [sparseExtraCachedCutCheck,Bool.and_eq_true] at h
  refine ⟨sparseCachedNatCutCheck_valid h.1,?_⟩
  intro hs
  cases he : S.extra with
  | none => simp [he] at hs
  | some R =>
    have hh := h.2
    rw [he] at hh
    exact sparseGeneralRefCheckL_sound hp hh

#print axioms sparseExtraCachedCutCheck_sound
end SelectionProjection.Certificate
