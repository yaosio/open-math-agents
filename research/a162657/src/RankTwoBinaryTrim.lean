import BinaryBlockClassification
namespace RankTwoBinaryTrim
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicRankBound BinaryPairBound
set_option maxHeartbeats 10000000

theorem odd_remainder {H T:ℕ} (h2:2∣H) (hC:H.Coprime T):T.Coprime 2 :=
  (hC.of_dvd_left h2).symm

/-- A factor of abundancy 2 can be deleted from a coprime odd remainder;
its factor of two in the numerator cannot cancel any odd denominator. -/
theorem remove_perfect {H T:ℕ} (hH:0<H) (hT:0<T) (hC:H.Coprime T)
    (hOdd:T.Coprime 2) (hPerf:sig H=2*H):Den (H*T)=Den T := by
  apply Nat.eq_of_factorization_eq (den_pos (U:=sig (H*T)) (Nat.mul_pos hH hT)).ne' (den_pos (U:=sig T) hT).ne'
  intro p
  change v p (Den (H*T))=v p (Den T)
  rw [den_v (Nat.mul_pos hH hT) (sig_pos (Nat.mul_pos hH hT)),den_v hT (sig_pos hT),sigmul hC,hPerf,v_mul hH hT,v_mul (Nat.mul_pos (by decide) hH) (sig_pos hT),v_mul (by decide :0<2) hH]
  by_cases hp:p=2
  · subst p
    have h0:v 2 T=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hOdd.symm)
    rw [h0];omega
  · have h0:v p 2=0:=by rw [show (2:ℕ)=2^1 by decide,v_qpow Nat.prime_two,if_neg hp]
    rw [h0];omega

/-- A bounded-rank-two block decomposition may lose its useful binary
bound only by containing a removable perfect block. The remaining bank
keeps the same topological SCC rank bound. -/
theorem trim_ordered {F T:ℕ} (hF:0<F) (hB:SCCRankBound.Bank 2 T):
    ∀ {R Z N:ℕ},CyclicBlockWalk.Walk F 2 R Z N→R.Coprime T→Den T∣Z→
    v 2 T≤cap (residualCap F 2) ∨
      ∃C U:ℕ,1<C∧SCCRankBound.Bank 2 U∧C.Coprime U∧U.Coprime 2∧T=C*U∧sig C=2*C := by
  induction hB with
  | empty =>
    intro R Z N hP hRC hPay
    exact Or.inl (by simp [v])
  | @first H T hH hCard hT hC hQuiet ih =>
    intro R Z N hP hRC hPay
    have hK:0<(2:ℕ):=by decide
    have hZ:0<Z:=(CyclicBlockWalk.invariant hF hK hP).2.1
    have hZbound:Z≤residualCap F 2:=(CyclicRankBound.bounds hF hK hP).1
    have hHp:0<H:=by omega
    have hTp:=SCCRankBound.positive hT
    have hPayH:=SCCRankBound.first_paid_block hZ hHp hTp hC hQuiet hPay
    by_cases h2:2∣H
    · have hOdd:=odd_remainder h2 hC
      rcases BinaryBlockClassification.classify hZ hH h2 hCard hPayH with hBound|hPerf
      · left
        have h0:v 2 T=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hOdd.symm)
        rw [v_mul hHp hTp,h0,add_zero]
        exact Nat.lt_two_pow_self.le.trans (hBound.trans (BinaryBlockClassification.cap_mono hZbound))
      · exact Or.inr ⟨H,T,hH,hT,hC,hOdd,rfl,hPerf⟩
    · have hHodd:H.Coprime 2:=(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
      have hD:H∣Z*sig H:=(ResidualPoweredCoupon.paid_iff hHp hZ).mp hPayH
      let Z':=Z*sig H/H
      have hEq:Z'*H=Z*sig H:=Nat.div_mul_cancel hD
      have hRCH:R.Coprime H:=hRC.of_dvd_right (dvd_mul_right _ _)
      have hRCT:R.Coprime T:=hRC.of_dvd_right (dvd_mul_left _ _)
      have hStep:=CyclicBlockWalk.Walk.next hP hH hCard hRCH hEq
      have hTail:Den T∣Z':=(ResidualPoweredCoupon.append_iff hZ hHp hTp hC hPayH).mp hPay
      rcases ih hStep (hRCT.mul_left hC) hTail with hBound|⟨C,U,hCpos,hUB,hCU,hUodd,hTform,hPerf⟩
      · left
        rw [v_mul hHp hTp,show v 2 H=0 from Nat.factorization_eq_zero_of_not_dvd h2,zero_add]
        exact hBound
      · have hHC:H.Coprime C:=hC.of_dvd_right (by rw [hTform];exact dvd_mul_right _ _)
        have hHU:H.Coprime U:=hC.of_dvd_right (by rw [hTform];exact dvd_mul_left _ _)
        have hQuietU:H.Coprime (sig U):=hQuiet.of_dvd_right (by rw [hTform,sigmul hCU];exact dvd_mul_left _ _)
        have hNew:SCCRankBound.Bank 2 (H*U):=SCCRankBound.Bank.first hH hCard hUB hHU hQuietU
        refine Or.inr ⟨C,H*U,hCpos,hNew,hHC.symm.mul_right hCU,hHodd.mul_left hUodd,?_,hPerf⟩
        rw [hTform];ring

/-- Every denominator attainable by a rank-two-SCC bank has a witness in
that same class with an explicitly bounded binary exponent. This is a
finite decision reduction, not a claim all targets have SCC rank two. -/
theorem bounded_binary_witness {n m:ℕ} (hn:0<n) (hB:SCCRankBound.Bank 2 m) (hDen:Den m=n):
    ∃m':ℕ,0<m'∧SCCRankBound.Bank 2 m'∧Den m'=n∧v 2 m'≤cap (residualCap n 2) := by
  rcases trim_ordered hn hB (CyclicBlockWalk.Walk.start (F:=n) (K:=2)) (Nat.coprime_one_left m) (by rw [hDen]) with hBound|hRemove
  · have hh:v 2 m≤cap (residualCap n 2):=by simpa using hBound
    exact ⟨m,SCCRankBound.positive hB,hB,hDen,hh⟩
  · obtain ⟨C,U,hC,hUB,hCU,hUodd,hForm,hPerf⟩:=hRemove
    have hUp:=SCCRankBound.positive hUB
    have hEq:Den (C*U)=Den U:=remove_perfect (by omega) hUp hCU hUodd hPerf
    have hDenU:Den U=n:=by rw [←hEq,←hForm];exact hDen
    exact ⟨U,hUp,hUB,hDenU,by rw [show v 2 U=0 from Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hUodd.symm)];exact Nat.zero_le _⟩

#print axioms bounded_binary_witness
end RankTwoBinaryTrim
