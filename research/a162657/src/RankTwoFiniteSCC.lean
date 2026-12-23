import RankTwoBlockSize
namespace RankTwoFiniteSCC
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicRankBound RankTwoBlockSize
set_option maxHeartbeats 10000000

def witnessCap (n:ℕ):ℕ:=(blockCap (residualCap n 2))^(rankCap n 2)

theorem blockCap_pos {F:ℕ} (hF:0<F):0<blockCap F:=by unfold blockCap;omega

theorem residualCap_pos {F:ℕ} (hF:0<F):0<residualCap F 2:=by unfold residualCap;positivity

/-- A paid SCC-rank-two ordered suffix has bounded size, except for one
removable perfect binary block. All other blocks have size bounded by
the same absolute residual cap, regardless of their source position. -/
theorem size_or_remove {F T:ℕ} (hF:0<F) (hB:SCCRankBound.Bank 2 T):
    ∀ {R Z N:ℕ},CyclicBlockWalk.Walk F 2 R Z N→R.Coprime T→Den T∣Z→
    T≤(blockCap (residualCap F 2))^T.primeFactors.card ∨
      ∃C U:ℕ,1<C∧2∣C∧SCCRankBound.Bank 2 U∧C.Coprime U∧U.Coprime 2∧T=C*U∧sig C=2*C := by
  induction hB with
  | empty =>
    intro R Z N hP hRC hPay
    exact Or.inl (by simp)
  | @first H T hH hCard hT hC hQuiet ih =>
    intro R Z N hP hRC hPay
    have hK:0<(2:ℕ):=by decide
    have hZ:0<Z:=(CyclicBlockWalk.invariant hF hK hP).2.1
    have hZbound:Z≤residualCap F 2:=(CyclicRankBound.bounds hF hK hP).1
    have hHp:0<H:=by omega
    have hTp:=SCCRankBound.positive hT
    have hPayH:=SCCRankBound.first_paid_block hZ hHp hTp hC hQuiet hPay
    rcases RankTwoBlockSize.size_or_perfect hZ hH hCard hPayH with hBound|⟨h2,hPerf⟩
    · have hD:H∣Z*sig H:=(ResidualPoweredCoupon.paid_iff hHp hZ).mp hPayH
      let Z':=Z*sig H/H
      have hEq:Z'*H=Z*sig H:=Nat.div_mul_cancel hD
      have hRCH:R.Coprime H:=hRC.of_dvd_right (dvd_mul_right _ _)
      have hRCT:R.Coprime T:=hRC.of_dvd_right (dvd_mul_left _ _)
      have hStep:=CyclicBlockWalk.Walk.next hP hH hCard hRCH hEq
      have hTail:Den T∣Z':=(ResidualPoweredCoupon.append_iff hZ hHp hTp hC hPayH).mp hPay
      rcases ih hStep (hRCT.mul_left hC) hTail with hBoundT|⟨C,U,hCpos,hC2,hUB,hCU,hUodd,hTform,hPerf⟩
      · left
        let B:=blockCap (residualCap F 2)
        have hB:0<B:=blockCap_pos (residualCap_pos hF)
        have hHBound:H≤B:=hBound.trans (blockCap_mono hZbound)
        have hRankH:0<H.primeFactors.card:=by
          apply card_pos.mpr
          apply nonempty_iff_ne_empty.mpr
          intro h
          rcases Nat.primeFactors_eq_empty.mp h with h|h <;> omega
        change H*T≤B^(H*T).primeFactors.card
        rw [Nat.primeFactors_mul hHp.ne' hTp.ne',card_union_of_disjoint hC.disjoint_primeFactors,pow_add]
        exact Nat.mul_le_mul (hHBound.trans (Nat.le_self_pow (by omega :H.primeFactors.card≠0) B)) hBoundT
      · have hHC:H.Coprime C:=hC.of_dvd_right (by rw [hTform];exact dvd_mul_right _ _)
        have hHU:H.Coprime U:=hC.of_dvd_right (by rw [hTform];exact dvd_mul_left _ _)
        have hQuietU:H.Coprime (sig U):=hQuiet.of_dvd_right (by rw [hTform,sigmul hCU];exact dvd_mul_left _ _)
        have hHodd:H.Coprime 2:=RankTwoBinaryTrim.odd_remainder hC2 hHC.symm
        have hNew:SCCRankBound.Bank 2 (H*U):=SCCRankBound.Bank.first hH hCard hUB hHU hQuietU
        refine Or.inr ⟨C,H*U,hCpos,hC2,hNew,hHC.symm.mul_right hCU,hHodd.mul_left hUodd,?_,hPerf⟩
        rw [hTform];ring
    · exact Or.inr ⟨H,T,hH,h2,hT,hC,RankTwoBinaryTrim.odd_remainder h2 hC,rfl,hPerf⟩

/-- Every denominator attainable by a witness of SCC rank at most two
has another witness in the same class within an explicit size bound.
This removes every arbitrary search cutoff, including the binary
exponent and number of SCCs. It does not assert that all n are attained
by this class. -/
theorem bounded_witness {n m:ℕ} (hn:0<n) (hB:SCCRankBound.Bank 2 m) (hDen:Den m=n):
    ∃m':ℕ,0<m'∧m'≤witnessCap n∧SCCRankBound.Bank 2 m'∧Den m'=n := by
  have hCapPos:0<blockCap (residualCap n 2):=blockCap_pos (residualCap_pos hn)
  let F:=n
  have hStart:CyclicBlockWalk.Walk n 2 1 n 0:=CyclicBlockWalk.Walk.start
  have hPay:Den m∣n:=by rw [hDen]
  rcases size_or_remove hn hB hStart (Nat.coprime_one_left m) hPay with hBound|⟨C,U,hC,hC2,hUB,hCU,hUodd,hForm,hPerf⟩
  · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<2) hB hDen
    exact ⟨m,SCCRankBound.positive hB,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hB,hDen⟩
  · have hUp:=SCCRankBound.positive hUB
    have hEq:Den (C*U)=Den U:=RankTwoBinaryTrim.remove_perfect (by omega) hUp hCU hUodd hPerf
    have hDenU:Den U=n:=by rw [←hEq,←hForm];exact hDen
    have hPayU:Den U∣n:=by rw [hDenU]
    rcases size_or_remove hn hUB hStart (Nat.coprime_one_left U) hPayU with hBound|⟨C',U',hC',hC'2,hUB',hCU',hUodd',hForm',hPerf'⟩
    · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<2) hUB hDenU
      exact ⟨U,hUp,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hUB,hDenU⟩
    · have hDiv:2∣U:=by rw [hForm'];exact dvd_mul_of_dvd_left hC'2 _
      exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp hUodd.symm) hDiv)

/-- Exact finite reduction for the class conjectured sufficient for
all two-prime targets: bounded rank-two SCC witnesses. -/
theorem finite_iff (n:ℕ) (hn:0<n):
    (∃m:ℕ,0<m∧SCCRankBound.Bank 2 m∧Den m=n) ↔
    ∃m:ℕ,0<m∧m≤witnessCap n∧SCCRankBound.Bank 2 m∧Den m=n := by
  constructor
  · rintro ⟨m,hm,hB,hD⟩;exact bounded_witness hn hB hD
  · rintro ⟨m,hm,hBound,hB,hD⟩;exact ⟨m,hm,hB,hD⟩

#print axioms size_or_remove
#print axioms bounded_witness
#print axioms finite_iff
end RankTwoFiniteSCC
