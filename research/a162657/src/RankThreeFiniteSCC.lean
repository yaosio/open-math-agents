import RankThreeBlockSize
namespace RankThreeFiniteSCC
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicRankBound RankThreeBlockSize
set_option maxHeartbeats 10000000

def witnessCap (n:ℕ):ℕ:=(blockCap (residualCap n 3))^(rankCap n 3)

theorem blockCap_pos {F:ℕ} (_hF:0<F):0<blockCap F:=RankThreeBlockSize.blockCap_pos F

theorem residualCap_pos {F:ℕ} (hF:0<F):0<residualCap F 3:=by unfold residualCap;positivity

/-- A paid SCC-rank-three ordered suffix has bounded size, except for one
removable perfect binary block. All other blocks have size bounded by
the same absolute residual cap, regardless of their source position. -/
theorem size_or_remove {F T:ℕ} (hF:0<F) (hB:SCCRankBound.Bank 3 T):
    ∀ {R Z N:ℕ},CyclicBlockWalk.Walk F 3 R Z N→R.Coprime T→Den T∣Z→
    T≤(blockCap (residualCap F 3))^T.primeFactors.card ∨
      ∃C U:ℕ,1<C∧2∣C∧SCCRankBound.Bank 3 U∧C.Coprime U∧U.Coprime 2∧T=C*U∧sig C=2*C := by
  induction hB with
  | empty =>
    intro R Z N hP hRC hPay
    exact Or.inl (by simp)
  | @first H T hH hCard hT hC hQuiet ih =>
    intro R Z N hP hRC hPay
    have hK:0<(3:ℕ):=by decide
    have hZ:0<Z:=(CyclicBlockWalk.invariant hF hK hP).2.1
    have hZbound:Z≤residualCap F 3:=(CyclicRankBound.bounds hF hK hP).1
    have hHp:0<H:=by omega
    have hTp:=SCCRankBound.positive hT
    have hPayH:=SCCRankBound.first_paid_block hZ hHp hTp hC hQuiet hPay
    rcases RankThreeBlockSize.size_or_split hZ hH hCard hPayH with hBound|⟨K,J,hK,hJ,hK2,hKJ,hJ2,hJrank,hHJ,hPerf⟩
    · have hD:H∣Z*sig H:=(ResidualPoweredCoupon.paid_iff hHp hZ).mp hPayH
      let Z':=Z*sig H/H
      have hEq:Z'*H=Z*sig H:=Nat.div_mul_cancel hD
      have hRCH:R.Coprime H:=hRC.of_dvd_right (dvd_mul_right _ _)
      have hRCT:R.Coprime T:=hRC.of_dvd_right (dvd_mul_left _ _)
      have hStep:=CyclicBlockWalk.Walk.next hP hH hCard hRCH hEq
      have hTail:Den T∣Z':=(ResidualPoweredCoupon.append_iff hZ hHp hTp hC hPayH).mp hPay
      rcases ih hStep (hRCT.mul_left hC) hTail with hBoundT|⟨C,U,hCpos,hC2,hUB,hCU,hUodd,hTform,hPerf⟩
      · left
        let B:=blockCap (residualCap F 3)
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
        have hNew:SCCRankBound.Bank 3 (H*U):=SCCRankBound.Bank.first hH hCard hUB hHU hQuietU
        refine Or.inr ⟨C,H*U,hCpos,hC2,hNew,hHC.symm.mul_right hCU,hHodd.mul_left hUodd,?_,hPerf⟩
        rw [hTform];ring
    · have hKH:K∣H:=by rw [hHJ];exact dvd_mul_right _ _
      have hJH:J∣H:=by rw [hHJ];exact dvd_mul_left _ _
      have hKT:K.Coprime T:=hC.of_dvd_left hKH
      have hJT:J.Coprime T:=hC.of_dvd_left hJH
      have hQuietJ:J.Coprime (sig T):=hQuiet.of_dvd_left hJH
      have hBT:SCCRankBound.Bank 3 (J*T):=by
        by_cases he:J=1
        · simpa [he] using hT
        · exact SCCRankBound.Bank.first (by omega) (hJrank.trans (by decide)) hT hJT hQuietJ
      refine Or.inr ⟨K,J*T,hK,hK2,hBT,hKJ.mul_right hKT,hJ2.mul_left (RankTwoBinaryTrim.odd_remainder hK2 hKT),?_,hPerf⟩
      rw [hHJ];ring

/-- Every denominator attainable by a witness of SCC rank at most two
has another witness in the same class within an explicit size bound.
This removes every arbitrary search cutoff, including the binary
exponent and number of SCCs. It does not assert that all n are attained
by this class. -/
theorem bounded_witness {n m:ℕ} (hn:0<n) (hB:SCCRankBound.Bank 3 m) (hDen:Den m=n):
    ∃m':ℕ,0<m'∧m'≤witnessCap n∧SCCRankBound.Bank 3 m'∧Den m'=n := by
  have hCapPos:0<blockCap (residualCap n 3):=blockCap_pos (residualCap_pos hn)
  let F:=n
  have hStart:CyclicBlockWalk.Walk n 3 1 n 0:=CyclicBlockWalk.Walk.start
  have hPay:Den m∣n:=by rw [hDen]
  rcases size_or_remove hn hB hStart (Nat.coprime_one_left m) hPay with hBound|⟨C,U,hC,hC2,hUB,hCU,hUodd,hForm,hPerf⟩
  · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<3) hB hDen
    exact ⟨m,SCCRankBound.positive hB,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hB,hDen⟩
  · have hUp:=SCCRankBound.positive hUB
    have hEq:Den (C*U)=Den U:=RankTwoBinaryTrim.remove_perfect (by omega) hUp hCU hUodd hPerf
    have hDenU:Den U=n:=by rw [←hEq,←hForm];exact hDen
    have hPayU:Den U∣n:=by rw [hDenU]
    rcases size_or_remove hn hUB hStart (Nat.coprime_one_left U) hPayU with hBound|⟨C',U',hC',hC'2,hUB',hCU',hUodd',hForm',hPerf'⟩
    · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<3) hUB hDenU
      exact ⟨U,hUp,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hUB,hDenU⟩
    · have hDiv:2∣U:=by rw [hForm'];exact dvd_mul_of_dvd_left hC'2 _
      exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp hUodd.symm) hDiv)

/-- Exact finite reduction for the class of potential witnesses for
all two-prime targets: bounded rank-three SCC witnesses. -/
theorem finite_iff (n:ℕ) (hn:0<n):
    (∃m:ℕ,0<m∧SCCRankBound.Bank 3 m∧Den m=n) ↔
    ∃m:ℕ,0<m∧m≤witnessCap n∧SCCRankBound.Bank 3 m∧Den m=n := by
  constructor
  · rintro ⟨m,hm,hB,hD⟩;exact bounded_witness hn hB hD
  · rintro ⟨m,hm,hBound,hB,hD⟩;exact ⟨m,hm,hB,hD⟩

#print axioms size_or_remove
#print axioms bounded_witness
#print axioms finite_iff
end RankThreeFiniteSCC
