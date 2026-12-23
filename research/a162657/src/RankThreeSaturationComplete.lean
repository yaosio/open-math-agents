import RankThreeHighCertificate
import RankThreeCubicCertificate
import RankThreeLinearClassification
import RankThreeQuadraticElementary
namespace RankThreeSaturationComplete
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open CyclicBlockWalk RankTwoSaturation RankThreeSaturationHigh
set_option maxHeartbeats 7000000

/-- Exact saturation of the first two rows in an ordered three-prime
block is possible ONLY for the triperfect blocks 120 and 672. Every
exponent case is elementary and kernel-checked, including the finite
certificates. No assumption of Nagell–Ljunggren is needed. -/
theorem classify {r s a b c:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2)
    (hrs:r<s) (ha:0<a) (hb:0<b) (hc:0<c)
    (h:row 2 a*row r b*row s c=sat 2*sat r):
    (r=3∧b=1∧c=1)∧((a=3∧s=5)∨(a=5∧s=7)):=by
  have hr3:3≤r:=by have :=hr.two_le;omega
  have hs2:s≠2:=by omega
  have hCore:=core_of_ratio hr hs h
  have hc1:c=1:=by
    by_contra hNo
    by_cases hc2:c=2
    · subst c
      exact RankThreeQuadraticElementary.no_quadratic hr hs hr2 hs2 hrs (by omega) hCore
    by_cases hc3:c=3
    · subst c
      have hA:4≤(2:ℕ)^(a+1):=by simpa using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) (show 2≤a+1 by omega)
      have hB:4≤r^(b+1):=(Nat.pow_le_pow_left hr.two_le 2).trans (Nat.pow_le_pow_right hr.pos (by omega))
      have hEven:Even ((2:ℕ)^(a+1)):=even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
      have hOdd:Odd (r^(b+1)):=(hr.odd_of_ne_two hr2).pow
      exact RankThreeCubicCertificate.no_cubic hs hs2 hA hB hEven hOdd hCore
    · exact RankThreeHighCertificate.no_high hr hs hr2 hs2 hrs ha hb (by omega) hCore
  rw [hc1] at hCore
  obtain ⟨hr3,hb2,hModes⟩:=RankThreeLinearClassification.linear_classification hr hs hr2 hrs (by omega) (by omega) hCore
  refine ⟨⟨hr3,by omega,hc1⟩,?_⟩
  rcases hModes with h1|h2
  · exact Or.inl ⟨by omega,h1.2⟩
  · exact Or.inr ⟨by omega,h2.2⟩

theorem only_two_blocks {r s a b c:ℕ} (hr:r.Prime) (hs:s.Prime) (hr2:r≠2)
    (hrs:r<s) (ha:0<a) (hb:0<b) (hc:0<c)
    (h:row 2 a*row r b*row s c=sat 2*sat r):
    2^a*r^b*s^c=120∨2^a*r^b*s^c=672:=by
  obtain ⟨⟨hr3,hb1,hc1⟩,hModes⟩:=classify hr hs hr2 hrs ha hb hc h
  rcases hModes with ⟨ha3,hs5⟩|⟨ha5,hs7⟩
  · left;rw [hr3,hb1,hc1,ha3,hs5];norm_num
  · right;rw [hr3,hb1,hc1,ha5,hs7];norm_num

#print axioms classify
#print axioms only_two_blocks
end RankThreeSaturationComplete
