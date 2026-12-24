import WeightedProjection
import WeightedRankTwoPoset
namespace SelectionProjection
open WeightedRankTwo

/-- If a projection leaves a second-smallest selection problem, use
the champion-weighted lower theorem instead of a uniform additive
charge. A valid champion-specific surcharge may be obtained by
minimizing the path-dependent projection charges over its compatible
runner-up choices. -/
theorem Cut.weighted_second_projection_bound {n m:ℕ} (C:Cut n m)
    (P:Fin n→Fin n→Prop) (Q:Fin m→Fin m→Prop) [DecidableRel Q] (t:Tree n)
    (z:Fin n→ℕ) (hz:Function.Injective z) (hzP:∀i j,P i j→z i<z j)
    (hIdeal:∀i j,P i j→j∈C.D→i∈C.D)
    (hFilter:∀i j,P i j→i∈C.U→j∈C.U)
    (hQ:∀i j,P (C.embed i) (C.embed j)→Q i j)
    (hQT:∀a b c,Q a b→Q b c→Q a c) (hQI:∀a,¬Q a a)
    (hm:2≤m) (b:ℕ) (fallback:Fin m) (hT:selectsWithin t P (C.D.card+1) b)
    (c:Fin m→ℕ)
    (hCharge:∀w:Fin m→ℕ,Function.Injective w→(∀i j,Q i j→w i<w j)→
      ∀r e:Fin m,(∀j,j≠r→w r<w j)→ rankCount w e=1→
      c r≤(lowerCharges P (C.extend z w) (C.embed e) C.D).card+
          (upperCharges P (C.extend z w) (C.embed e) C.U).card):
    measure (posetBank Q c)≤2^(b+2):=by
  let u:=t.project C.keep fallback (C.fixed z)
  have hwBound (w:Fin m→ℕ) (hw:Function.Injective w) (hW:∀i j,Q i j→w i<w j):=
    C.weighted_adversarial_projection P Q t z hz hzP hIdeal hFilter hQ
      (C.D.card+1) b (by omega) (by omega) fallback hT w hw hW
  apply weighted_second_lower u Q hQT hQI c b
  · intro w hw hW
    have h:= (hwBound w hw hW).1
    change rankCount w (u.run w)=1
    simpa using h
  · intro w hw hW r hr
    obtain ⟨hRank,hCost⟩:=hwBound w hw hW
    have hRank':rankCount w (u.run w)=1:=by simpa [u] using hRank
    have hC:=hCharge w hw hW r (u.run w) hr hRank'
    change (u.trace w).length+
      (lowerCharges P (C.extend z w) (C.embed (u.run w)) C.D).card+
      (upperCharges P (C.extend z w) (C.embed (u.run w)) C.U).card≤b at hCost
    omega

#print axioms Cut.weighted_second_projection_bound
end SelectionProjection
