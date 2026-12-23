import SeventeenSixRankThree
import OddRankSquaredBound
namespace SeventeenSixCouponObstruction
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation CyclicRankBound FinitePoweredPath SeventeenSixRankThree
set_option maxHeartbeats 10000000

theorem row_two_no {a b:ℕ} (ha:0<a) (hb:0<b)
    (hEq:row 2 a*row 3 b=17/6):False:=by
  have hX0:0≤row 2 a:=(row_bounds (by decide :2≤2)).1
  have hY0:0≤row 3 b:=(row_bounds (by decide :2≤3)).1
  have hXU:row 2 a≤2:=by simpa only [show sat 2=2 by norm_num [sat]] using (row_lt_sat (a:=a) (by decide :2≤2)).le
  have hYU:row 3 b≤3/2:=by simpa only [show sat 3=3/2 by norm_num [sat]] using (row_lt_sat (a:=b) (by decide :2≤3)).le
  by_cases hb1:b=1
  · subst b
    have hy:row 3 1=4/3:=by norm_num [row,G,Finset.sum_range_succ]
    have hU:=mul_le_mul hXU hy.le hY0 (by norm_num)
    rw [hEq] at hU
    norm_num at hU
  · by_cases ha3:a≤3
    · have hx:row 2 a≤15/8:=by
        have hh:=row_mono (by decide :2≤2) ha3
        norm_num [row,G,Finset.sum_range_succ] at hh ⊢
        exact hh
      have hU:=mul_le_mul hx hYU hY0 (by norm_num)
      rw [hEq] at hU
      norm_num at hU
    · by_cases ha4:a=4
      · subst a
        have hx:row 2 4=31/16:=by norm_num [row,G,Finset.sum_range_succ]
        by_cases hb2:b=2
        · subst b
          norm_num [row,G,Finset.sum_range_succ] at hEq
        · have hy:40/27≤row 3 b:=by
            have hh:=row_mono (by decide :2≤3) (by omega :3≤b)
            norm_num [row,G,Finset.sum_range_succ] at hh ⊢
            exact hh
          have hL:=mul_le_mul hx.ge hy (by norm_num) hX0
          rw [hEq] at hL
          norm_num at hL
      · have hx:63/32≤row 2 a:=by
          have hh:=row_mono (by decide :2≤2) (by omega :5≤a)
          norm_num [row,G,Finset.sum_range_succ] at hh ⊢
          exact hh
        have hy:13/9≤row 3 b:=by
          have hh:=row_mono (by decide :2≤3) (by omega :2≤b)
          norm_num [row,G,Finset.sum_range_succ] at hh ⊢
          exact hh
        have hL:=mul_le_mul hx hy (by norm_num) hX0
        rw [hEq] at hL
        norm_num at hL

/-- General support-size bound used to pin down the only possible
integer stock residual for a 17-credit coupon from stock six. -/
theorem rank_three_ratio_sq {H:ℕ} (hH:0<H) (hRank:H.primeFactors.card≤3):
    ((sig H:ℚ)/H)^2≤28:=by
  obtain ⟨S,hCard,hR⟩:=CyclicRankBound.odd_image_ledger hH
  let w (k:ℕ):ℚ:=row (base k) (H.factorization (base k))
  have hW:∀k∈S,0≤w k∧w k≤(2*(k:ℚ)+3)/(2*(k:ℚ)+2):=by
    intro k _
    have hb:2≤base k:=by unfold base;omega
    have hh:=row_bounds (e:=H.factorization (base k)) hb
    unfold w
    refine ⟨hh.1,?_⟩
    convert hh.2 using 1
    simp [base,Nat.cast_add,Nat.cast_mul]
    congr 1
    ring
  have hSq:=OddRankSquaredBound.product_card_square S w hW
  have hC:(S.card:ℚ)≤3:=by exact_mod_cast hCard.trans hRank
  have hNonneg:0≤(sig H:ℚ)/H:=by positivity
  have hR2:=pow_le_pow_left₀ hNonneg hR 2
  change ((sig H:ℚ)/H)^2≤(2*∏k∈S,w k)^2 at hR2
  calc
    _≤(2*∏k∈S,w k)^2:=hR2
    _=4*(∏k∈S,w k)^2:=by ring
    _≤4*(2*(S.card:ℚ)+1):=mul_le_mul_of_nonneg_left hSq (by norm_num)
    _≤28:=by linarith

theorem no_exact_ratio {H:ℕ} (hH:0<H) (hRank:H.primeFactors.card≤3)
    (h6:6∣H) (hEq:((sig H:ℚ)/H)=17/6):False:=by
  classical
  have h2:2∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,(by decide :2∣6).trans h6,hH.ne'⟩
  have h3:3∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨by decide,(by decide :3∣6).trans h6,hH.ne'⟩
  let P:=H.primeFactors.erase 2
  let T:=P.erase 3
  have h3P:3∈P:=mem_erase.mpr ⟨by decide,h3⟩
  have hS:insert 2 (insert 3 T)=H.primeFactors:=by
    unfold T P
    rw [insert_erase h3P,insert_erase h2]
  have hT2:2∉T:=fun h=>notMem_erase 2 _ (mem_erase.mp h).2
  have hT3:3∉T:=notMem_erase _ _
  have hCard:T.card≤1:=by
    rw [←hS,card_insert_of_notMem (show 2∉insert 3 T by simp [hT2]),card_insert_of_notMem hT3] at hRank
    omega
  let a:=H.factorization 2
  let b:=H.factorization 3
  have ha:0<a:=Nat.prime_two.factorization_pos_of_dvd hH.ne' (Nat.mem_primeFactors.mp h2).2.1
  have hb:0<b:=(by decide : (3:ℕ).Prime).factorization_pos_of_dvd hH.ne' (Nat.mem_primeFactors.mp h3).2.1
  have hRat:=ratio_rows hH
  rw [←hS,prod_insert (show 2∉insert 3 T by simp [hT2]),prod_insert hT3] at hRat
  by_cases h0:T=∅
  · rw [h0,prod_empty,mul_one,hEq] at hRat
    exact row_two_no ha hb hRat.symm
  · have h1:T.card=1:=by
      have hp:0<T.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
      omega
    obtain ⟨r,hrT⟩:=card_eq_one.mp h1
    have hrM:r∈T:=by rw [hrT];simp
    have hrH:r∈H.primeFactors:=(mem_erase.mp (mem_erase.mp hrM).2).2
    have hr: r.Prime:=(Nat.mem_primeFactors.mp hrH).1
    have hr5:5≤r:=by
      have h2r:r≠2:=fun h=>hT2 (h ▸ hrM)
      have h3r:r≠3:=fun h=>hT3 (h ▸ hrM)
      have hR:=hr.two_le
      by_contra! hn
      interval_cases r <;> contradiction
    let c:=H.factorization r
    have hc:0<c:=hr.factorization_pos_of_dvd hH.ne' (Nat.mem_primeFactors.mp hrH).2.1
    rw [hrT,prod_singleton,hEq] at hRat
    have hEqR:row 2 a*row 3 b*row r c=17/6:=by
      unfold a b c
      simpa [mul_assoc] using hRat.symm
    have hCore:6*G 2 (a+1)*G 3 (b+1)*G r (c+1)=17*2^a*3^b*r^c:=by
      have hh:=hEqR
      unfold row at hh
      field_simp at hh
      calc
        _=G 2 (a+1)*G 3 (b+1)*G r (c+1)*6:=by ring
        _=2^a*3^b*r^c*17:=by exact_mod_cast hh
        _=_:=by ring
    exact no_ratio hr hr5 ha hb hc hCore hEqR

/-- A p-free rank-three bank paid by six cannot give any numerator
credit to p=17, even with arbitrary prime choices and exponents. -/
theorem no_coupon {H:ℕ} (hH:0<H) (hRank:H.primeFactors.card≤3)
    (h17:¬17∣H) (hP:17∣sig H):¬H∣6*sig H:=by
  intro hPay
  let Z:=6*sig H/H
  have hZE:Z*H=6*sig H:=Nat.div_mul_cancel hPay
  have hZ:0<Z:=Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hZE
    exact (Nat.mul_pos (by decide :0<(6:ℕ)) (sig_pos hH)).ne' hZE.symm)
  have hDiv:17∣Z:=by
    have hh:17∣Z*H:=by rw [hZE];exact dvd_mul_of_dvd_right hP _
    exact ((by decide : (17:ℕ).Prime).dvd_mul.mp hh).resolve_right h17
  have hZQ:(Z:ℚ)=6*((sig H:ℚ)/H):=by
    rw [←mul_div_assoc]
    apply (eq_div_iff (by positivity : (H:ℚ)≠0)).2
    exact_mod_cast hZE
  have hB:=rank_three_ratio_sq hH hRank
  have hZB:(Z:ℚ)^2≤36*28:=by rw [hZQ,mul_pow];norm_num;linarith
  have hZ34:Z<34:=by
    by_contra! hh
    have hQ:(34:ℚ)≤Z:=by exact_mod_cast hh
    have hSq:=pow_le_pow_left₀ (by norm_num :0≤(34:ℚ)) hQ 2
    norm_num at hSq hZB
    linarith
  have hZ17:Z=17:=by
    obtain ⟨k,hk⟩:=hDiv
    omega
  have h6:6∣H:=by
    have hD:6∣17*H:=by rw [←hZ17,hZE];exact dvd_mul_right _ _
    exact (by decide : (6:ℕ).Coprime 17).dvd_of_dvd_mul_left hD
  have hEq:((sig H:ℚ)/H)=17/6:=by rw [hZ17] at hZQ;linarith
  exact no_exact_ratio hH hRank h6 hEq

#print axioms no_exact_ratio
#print axioms no_coupon
end SeventeenSixCouponObstruction
