import PackedExtraData
import PackedClaimData
import CheckedClaimArray
namespace SelectionProjection.Certificate.CoverageGeneral
open MaskGeneral

/-- Each chunk reads a small local prior table rather than unfolding a
global certificate. Its earlier claims are supplied by checked facts
from previous chunks. Strict earlier indices still exclude cycles. -/
def chunkC (prior curr : Array PackedClaim) : ClaimLookup :=
  fun i => if i<prior.size then prior[i]? else curr[i-prior.size]?

def chunkR (p : ℕ) (rules : Array ExtraRule) : ℕ → Option ExtraRule :=
  fun i => if p≤i then rules[i-p]? else none

theorem chunkPrior_sound (xs : Array CheckedClaim) (prior curr : Array PackedClaim)
    (he : CheckedClaim.claims xs=prior) :
    ∀ i<prior.size,∀ c,chunkC prior curr i=some c→c.Sound := by
  intro i hi c hc
  unfold chunkC at hc
  simp only [if_pos hi] at hc
  apply CheckedClaim.claims_sound xs c
  rw [he]
  exact Array.mem_iff_getElem?.mpr ⟨i,hc⟩

theorem checkChunk_sound (C : ClaimLookup) (R : ℕ → Option ExtraRule) (p n : ℕ)
    (hp : ∀ i<p,∀ c,C i=some c→c.Sound)
    (h : (List.range' p n).all (checkAt C R)=true) :
    ∀ i<p+n,∀ c,C i=some c→c.Sound := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi c hc
    by_cases hpi : i<p
    · exact hp i hpi c hc
    · have hm : i∈List.range' p n := by
        exact List.mem_range'_1.mpr ⟨by omega,hi⟩
      have hh := List.all_eq_true.mp h i hm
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
#print axioms checkChunk_sound
end SelectionProjection.Certificate.CoverageGeneral
