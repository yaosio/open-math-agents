import NatClassFirst
namespace SelectionProjection.Certificate

structure CachedNatCut where
  spec : CutSpec
  rows : Array ℕ
  deriving Inhabited

/-- A projected row table is checked once per distinct cut, not
recomputed for each of the first comparisons excluded by this cut. -/
def cachedNatCutCheck (n : ℕ) (P : Array ℕ) (k b : ℕ) (S : CachedNatCut) : Bool :=
  linearCutSpecCheck (decode n P) k b S.spec &&
  let m := S.spec.cut.m
  let expected := rawInducedRows n m P S.spec.cut.embed
  allNat m (fun i => decide (S.rows[i]! = expected[i]!))

theorem cachedNatCutCheck_sound {n : ℕ} {P : Array ℕ} {k b : ℕ} {S : CachedNatCut}
    (hn : 0<n) (h : cachedNatCutCheck n P k b S = true) :
    linearCutSpecCheck (decode n P) k b S.spec = true ∧
      decode S.spec.cut.m S.rows = (S.spec.cut.unpack hn).induced (decode n P) := by
  simp only [cachedNatCutCheck,Bool.and_eq_true,allNat_iff,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  rw [←rawInducedRows_eq P S.spec.cut hn]
  funext i j
  unfold decode
  rw [h.2 i]
#print axioms cachedNatCutCheck_sound
end SelectionProjection.Certificate
