import AtomicRankTwoSearch
namespace CleanRankTwoBank
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Ordered SCC-rank-two bank containing no even perfect component.
Perfect components are irrelevant to odd remainders, so this class is
sufficient for the existence of a rank-two witness. -/
inductive Bank : ℕ→Prop
  | empty : Bank 1
  | first {H T:ℕ} (hH:1<H) (hCard:H.primeFactors.card≤2) (hT:Bank T)
      (hC:H.Coprime T) (hQuiet:H.Coprime (sig T)) (hNon:sig H≠2*H) :Bank (H*T)

theorem to_bank {R} (hB:Bank R):SCCRankBound.Bank 2 R:=by
  induction hB with
  | empty=>exact SCCRankBound.Bank.empty
  | first hH hCard hT hC hQ hN ih=>exact SCCRankBound.Bank.first hH hCard ih hC hQ

theorem positive {R} (hB:Bank R):0<R:=SCCRankBound.positive (to_bank hB)

theorem odd_clean {R} (hB:SCCRankBound.Bank 2 R) (hOdd:R.Coprime 2):Bank R:=by
  induction hB with
  | empty=>exact Bank.empty
  | @first H T hH hCard hT hC hQuiet ih =>
    obtain ⟨hHO,hTO⟩:=Nat.coprime_mul_iff_left.mp hOdd
    have hNon:sig H≠2*H:=by
      intro hh
      have hD:H∣sig H:=by rw [hh];exact dvd_mul_left _ _
      have h2:2∣H:=(StockPrimeNecessary.rank_two_integral hH hCard hD).1
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hHO.symm) h2
    exact Bank.first hH hCard (ih hTO) hC hQuiet hNon

theorem clean_or_remove {R} (hB:SCCRankBound.Bank 2 R):Bank R ∨
    ∃C U:ℕ,1<C∧2∣C∧Bank U∧C.Coprime U∧U.Coprime 2∧R=C*U∧sig C=2*C := by
  induction hB with
  | empty=>exact Or.inl Bank.empty
  | @first H T hH hCard hT hC hQuiet ih =>
    by_cases hPerf:sig H=2*H
    · have h2:2∣H:=(StockPrimeNecessary.rank_two_integral hH hCard (by rw [hPerf];exact dvd_mul_left _ _)).1
      have hOdd:=RankTwoBinaryTrim.odd_remainder h2 hC
      exact Or.inr ⟨H,T,hH,h2,odd_clean hT hOdd,hC,hOdd,rfl,hPerf⟩
    · rcases ih with hClean|⟨C,U,hCpos,h2C,hUB,hCU,hUodd,hForm,hSig⟩
      · exact Or.inl (Bank.first hH hCard hClean hC hQuiet hPerf)
      · have hHC:H.Coprime C:=hC.of_dvd_right (by rw [hForm];exact dvd_mul_right _ _)
        have hHU:H.Coprime U:=hC.of_dvd_right (by rw [hForm];exact dvd_mul_left _ _)
        have hQ:H.Coprime (sig U):=hQuiet.of_dvd_right (by rw [hForm,sigmul hCU];exact dvd_mul_left _ _)
        have hHO:=RankTwoBinaryTrim.odd_remainder h2C hHC.symm
        exact Or.inr ⟨C,H*U,hCpos,h2C,Bank.first hH hCard hUB hHU hQ hPerf,hHC.symm.mul_right hCU,hHO.mul_left hUodd,by rw [hForm];ring,hSig⟩

theorem clean_witness {n m:ℕ} (hB:SCCRankBound.Bank 2 m) (hD:Den m=n):∃m':ℕ,0<m'∧Bank m'∧Den m'=n := by
  rcases clean_or_remove hB with h|⟨C,U,hC,hC2,hU,hCU,hOdd,hForm,hSig⟩
  · exact ⟨m,positive h,h,hD⟩
  · have hUp:=positive hU
    have hEq:=RankTwoBinaryTrim.remove_perfect (by omega :0<C) hUp hCU hOdd hSig
    exact ⟨U,hUp,hU,by rw [←hEq,←hForm];exact hD⟩

#print axioms clean_or_remove
#print axioms clean_witness
end CleanRankTwoBank
