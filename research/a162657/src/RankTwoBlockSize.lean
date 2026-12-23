import RankTwoPowerBound
namespace RankTwoBlockSize
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoPrimeBound RankTwoPowerBound
set_option maxHeartbeats 10000000

def blockCap (F:ℕ):ℕ:=(rowCap F (primeCap F))^2+F

theorem blockCap_mono {F Z:ℕ} (h:F≤Z):blockCap F≤blockCap Z:=by unfold blockCap rowCap primeCap;gcongr

/-- Every nontrivial paid block of rank at most two is bounded in size
by its external stock alone, or is an even perfect block. -/
theorem size_or_perfect {F H:ℕ} (hF:0<F) (hH:1<H) (hCard:H.primeFactors.card≤2)
    (hPay:Den H∣F):H≤blockCap F ∨ (2∣H∧sig H=2*H) := by
  classical
  have hHp:0<H:=by omega
  have hNon:0<H.primeFactors.card:=by
    apply card_pos.mpr
    apply nonempty_iff_ne_empty.mpr
    intro h
    rcases Nat.primeFactors_eq_empty.mp h with h|h <;> omega
  by_cases hOne:H.primeFactors.card=1
  · obtain ⟨p,hP⟩:=card_eq_one.mp hOne
    have hp:p.Prime:=(Nat.mem_primeFactors.mp (by rw [hP];exact mem_singleton_self _)).1
    have hForm:H=p^(v p H):=by
      have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne'
      rw [hP,prod_singleton] at hh
      exact hh
    rw [hForm,OneCarrierDonor.den_prime_pow hp] at hPay
    left
    have hLe:=Nat.le_of_dvd hF hPay
    rw [←hForm] at hLe
    exact hLe.trans (Nat.le_add_left _ _)
  · have hTwo:H.primeFactors.card=2:=by omega
    obtain ⟨p,r,hne,hSupport⟩:=card_eq_two.mp hTwo
    have hOrd:∃x y:ℕ,x<y∧H.primeFactors={x,y}:=by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨p,r,h,hSupport⟩
      · exact ⟨r,p,h,by rw [hSupport];exact pair_comm _ _⟩
    obtain ⟨x,y,hxy,hS⟩:=hOrd
    have hx:x∈H.primeFactors:=by rw [hS];exact mem_insert_self _ _
    have hy:y∈H.primeFactors:=by rw [hS];simp
    have hp: x.Prime:=(Nat.mem_primeFactors.mp hx).1
    have hr: y.Prime:=(Nat.mem_primeFactors.mp hy).1
    let a:=v x H
    let b:=v y H
    have ha:0<a:=hp.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp hx).2.1
    have hb:0<b:=hr.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp hy).2.1
    have hForm:H=x^a*y^b:=by
      have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne'
      rw [hS,prod_pair hxy.ne] at hh
      exact hh
    have hD:H∣F*sig H:=(ResidualPoweredCoupon.paid_iff hHp hF).mp hPay
    let Z:=F*sig H/H
    have hEq:Z*H=F*sig H:=Nat.div_mul_cancel hD
    have hZ:0<Z:=lt_trans hF (step_strict hF hH hEq)
    obtain ⟨r,hrS,hrF⟩:=actual_anchor hF hH (by decide :0<2) hCard hEq
    have hAnchor:x≤2*(F+1):=by
      rw [hS] at hrS
      rcases mem_insert.mp hrS with h|h
      · subst r;exact hrF
      · have h:r=y:=mem_singleton.mp h
        subst r;exact hxy.le.trans hrF
    have hRatio:(Z:ℚ)/F=(sig H:ℚ)/H:=by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      exact_mod_cast (hEq.trans (Nat.mul_comm F (sig H)))
    rw [ratio_rows hHp,hS,prod_pair hxy.ne] at hRatio
    rcases pair_power_bound hF hZ hp hr hxy.le ha hb hAnchor hRatio with ⟨hA,hB⟩|⟨hx2,hb1,hy1⟩
    · left
      rw [hForm]
      have hh:=Nat.mul_le_mul hA hB
      exact hh.trans (by unfold blockCap;rw [pow_two];omega)
    · right
      have h2:2∣H:=by rw [hForm,hx2];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      refine ⟨h2,?_⟩
      have hC:(x^a).Coprime (y^b):=((Nat.coprime_primes hp hr).mpr hxy.ne).pow _ _
      rw [hForm,sigmul hC,gpow hp,gpow hr,hx2,hb1,pow_one]
      have hG:G 2 (a+1)=y:=by rw [hy1];simpa using G_sub_one 2 (a+1) (by decide)
      have hG2:G y 2=y+1:=by simp [G,sum_range_succ,add_comm]
      rw [show 1+1=2 by decide,hG,hG2]
      have hh:y+1=2^(a+1):=by
        rw [hy1]
        have hPos:0<2^(a+1):=by positivity
        omega
      rw [hh,pow_succ];ring

#print axioms size_or_perfect
end RankTwoBlockSize
