import RankTwoFiniteSCC
namespace StockPrimeNecessary
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation
set_option maxHeartbeats 10000000

/-- A nontrivial multiply-perfect bank with at most two prime factors
must be even and perfect. This includes all arbitrary exponents. -/
theorem rank_two_integral {H:ℕ} (hH:1<H) (hCard:H.primeFactors.card≤2) (hD:H∣sig H):
    2∣H∧sig H=2*H := by
  classical
  have hHp:0<H:=by omega
  let Z:=sig H/H
  have hEq:Z*H=sig H:=Nat.div_mul_cancel hD
  have hZ:1<Z:=by
    by_contra! h
    have hh:=Nat.mul_le_mul_right H h
    rw [hEq,one_mul] at hh
    exact (not_le_of_gt (CyclicBlockWalk.sig_strict hH)) hh
  have hRatio:(Z:ℚ)=(sig H:ℚ)/H:=(eq_div_iff (by positivity : (H:ℚ)≠0)).2 (by exact_mod_cast hEq)
  have hPos:0<H.primeFactors.card:=by
    apply card_pos.mpr
    apply nonempty_iff_ne_empty.mpr
    intro h
    rcases Nat.primeFactors_eq_empty.mp h with h|h <;> omega
  by_cases hOne:H.primeFactors.card=1
  · obtain ⟨p,hP⟩:=card_eq_one.mp hOne
    have hp:p.Prime:=(Nat.mem_primeFactors.mp (by rw [hP];exact mem_singleton_self _)).1
    rw [ratio_rows hHp,hP,prod_singleton] at hRatio
    have hh:(Z:ℚ)<2:=hRatio ▸ (row_lt_sat (a:=H.factorization p) hp.two_le).trans_le (sat_bounds hp.two_le).2
    have h2:(2:ℚ)≤Z:=by exact_mod_cast hZ
    linarith
  · have hTwo:H.primeFactors.card=2:=by omega
    obtain ⟨p,r,hne,hP⟩:=card_eq_two.mp hTwo
    have hOrd:∃x y:ℕ,x<y∧H.primeFactors={x,y}:=by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨p,r,h,hP⟩
      · exact ⟨r,p,h,by rw [hP];exact pair_comm _ _⟩
    obtain ⟨p,r,hpr,hP⟩:=hOrd
    have hp:p.Prime:=(Nat.mem_primeFactors.mp (by rw [hP];exact mem_insert_self _ _)).1
    have hr:r.Prime:=(Nat.mem_primeFactors.mp (by rw [hP];simp)).1
    rw [ratio_rows hHp,hP,prod_pair hpr.ne] at hRatio
    have hr3:3≤r:=by have hh:=hp.two_le;omega
    have hrQ:(3:ℚ)≤r:=by exact_mod_cast hr3
    have hrSat:sat r≤3/2:=by unfold sat;apply (div_le_iff₀ (by linarith)).2;linarith
    have hRowP:=row_lt_sat (a:=H.factorization p) hp.two_le
    have hRowR:=row_lt_sat (a:=H.factorization r) hr.two_le
    have hRpos:0<sat r:=zero_lt_one.trans_le (sat_bounds hr.two_le).1
    have hPN:0≤row p (H.factorization p):=(row_bounds hp.two_le).1
    have hRN:0≤row r (H.factorization r):=(row_bounds hr.two_le).1
    have hZ3:(Z:ℚ)<3:=by
      rw [hRatio]
      calc
        _≤2*row r (H.factorization r):=mul_le_mul_of_nonneg_right (hRowP.le.trans (sat_bounds hp.two_le).2) hRN
        _<2*sat r:=mul_lt_mul_of_pos_left hRowR (by norm_num)
        _≤3:=by linarith
    have hZ2:Z=2:=by
      have hh:Z<3:=by exact_mod_cast hZ3
      omega
    have hp2:p=2:=by
      by_contra h
      have hp3:3≤p:=by have hh:=hp.two_le;omega
      have hr5:5≤r:=by
        have hh:=hr.eq_two_or_odd
        omega
      have hpQ:(3:ℚ)≤p:=by exact_mod_cast hp3
      have hrQ':(5:ℚ)≤r:=by exact_mod_cast hr5
      have hPS:sat p≤3/2:=by unfold sat;apply (div_le_iff₀ (by linarith)).2;linarith
      have hRS:sat r≤5/4:=by unfold sat;apply (div_le_iff₀ (by linarith)).2;linarith
      have hB:=mul_le_mul (hRowP.le.trans hPS) (hRowR.le.trans hRS) hRN (by norm_num :0≤(3/2:ℚ))
      rw [←hRatio,hZ2] at hB
      norm_num at hB
    refine ⟨(Nat.mem_primeFactors.mp (by rw [hP,hp2];exact mem_insert_self _ _)).2.1,?_⟩
    rw [hZ2] at hEq
    exact hEq.symm

/-- Every nonperfect paid rank-two block contains a prime from the current
external stock. Thus a practical rank-two search anchors at a factor of
F rather than enumerating every possible prime up to a coarse bound. -/
theorem stock_prime_or_perfect {F H:ℕ} (hF:0<F) (hH:1<H) (hCard:H.primeFactors.card≤2)
    (hPay:Den H∣F): (∃p∈F.primeFactors,p∈H.primeFactors) ∨ (2∣H∧sig H=2*H) := by
  by_cases h:∃p∈F.primeFactors,p∈H.primeFactors
  · exact Or.inl h
  · right
    have hHp:0<H:=by omega
    have hDisj:Disjoint F.primeFactors H.primeFactors:=Finset.disjoint_left.mpr (fun {p} hp hq=>h ⟨p,hp,hq⟩)
    have hC:F.Coprime H:=(Nat.disjoint_primeFactors hF.ne' hHp.ne').mp hDisj
    have hD:= (ResidualPoweredCoupon.paid_iff hHp hF).mp hPay
    exact rank_two_integral hH hCard (hC.symm.dvd_of_dvd_mul_left hD)

#print axioms stock_prime_or_perfect
end StockPrimeNecessary
