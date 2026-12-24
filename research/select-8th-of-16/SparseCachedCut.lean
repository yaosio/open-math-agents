import SparseProjection
import CachedNatCut
namespace SelectionProjection.Certificate

def sparseCachedNatCutCheck (n : ℕ) (P : Array ℕ) (k b : ℕ) (S : CachedNatCut) : Bool :=
  (if hn : 0<n then sparseProjectionCheck P (S.spec.cut.unpack hn) k b S.spec.charge else false) &&
  let m := S.spec.cut.m
  let expected := rawInducedRows n m P S.spec.cut.embed
  allNat m (fun i => decide (S.rows[i]! = expected[i]!))

theorem sparseCachedNatCutCheck_valid {n : ℕ} {P : Array ℕ} {k b : ℕ} {S : CachedNatCut}
    (h : sparseCachedNatCutCheck n P k b S = true) : cachedNatCutCheck n P k b S = true := by
  simp only [sparseCachedNatCutCheck,cachedNatCutCheck,Bool.and_eq_true,linearCutSpecCheck] at *
  refine ⟨?_,h.2⟩
  by_cases hn : 0<n
  · simp only [dif_pos hn] at h ⊢
    exact sparseProjectionCheck_valid h.1
  · simp [hn] at h
#print axioms sparseCachedNatCutCheck_valid
end SelectionProjection.Certificate
