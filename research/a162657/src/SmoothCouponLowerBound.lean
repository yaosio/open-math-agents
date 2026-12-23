import SmoothStockCoupon
import CyclicRankBound
namespace SmoothCouponLowerBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk FinitePoweredPath
set_option maxHeartbeats 9000000

/-- If all prime bases are strictly below the new odd prime p, the
square of the abundancy is at most 4(p−2). No exponent restriction. -/
theorem ratio_bound {H p:ℕ} (hH:0<H) (hp:p.Prime) (hp3:3≤p)
    (hS:∀r∈H.primeFactors,r<p):
    ((sig H:ℚ)/H)^2≤4*((p:ℚ)-2):=by
  classical
  let P:=H.primeFactors.erase 2
  let S:=P.image CyclicRankBound.idx
  let N:=(p-3)/2
  have hBase (r:ℕ) (hr:r∈P):base (CyclicRankBound.idx r)=r:=
    CyclicRankBound.base_idx (Nat.mem_primeFactors.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1
  have hInj:Set.InjOn CyclicRankBound.idx (↑P:Set ℕ):=by
    intro r hr s hs h
    have h1:=hBase r hr
    have h2:=hBase s hs
    rw [h] at h1
    exact h1.symm.trans h2
  let w (k:ℕ):ℚ:=row (base k) (H.factorization (base k))
  have hProd:(∏ k∈S,w k)=∏r∈P,row r (H.factorization r):=by
    unfold S
    rw [prod_image hInj]
    apply prod_congr rfl
    intro r hr
    simp only [w,hBase r hr]
  have hPodd:p%2=1:=by
    rcases hp.eq_two_or_odd with h|h
    · omega
    · omega
  have hN:2*N+1=p-2:=by unfold N;omega
  have hSub:S⊆range N:=by
    intro k hk
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hk
    have hlt:=hS r (mem_erase.mp hr).2
    have hb:=hBase r hr
    unfold base at hb
    exact mem_range.mpr (by omega)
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
  have hSquare:=FinitePoweredBudget.product_square_bound hSub w hW
  have hNonneg:0≤∏ k∈S,w k:=prod_nonneg fun k hk=>(hW k hk).1
  have hR:((sig H:ℚ)/H)≤2*∏ k∈S,w k:=by
    rw [ratio_rows hH,hProd]
    rw [hProd] at hNonneg
    by_cases h2:2∈H.primeFactors
    · have hSet:insert 2 P=H.primeFactors:=insert_erase h2
      rw [←hSet,prod_insert (notMem_erase _ _)]
      have hb:row 2 (H.factorization 2)≤2:=by
        have hh:=(row_bounds (p:=2) (e:=H.factorization 2) (by decide)).2
        norm_num at hh;exact hh
      exact mul_le_mul_of_nonneg_right hb hNonneg
    · have hSet:P=H.primeFactors:=erase_eq_of_notMem h2
      rw [hSet] at hNonneg ⊢
      linarith
  have hNQ:2*(N:ℚ)+1=(p:ℚ)-2:=by
    have hh:2*N+1+2=p:=by omega
    have hhQ:(2:ℚ)*N+1+2=p:=by exact_mod_cast hh
    linarith
  have hR0:0≤(sig H:ℚ)/H:=by positivity
  have hR2:=pow_le_pow_left₀ hR0 hR 2
  rw [hNQ] at hSquare
  calc
    _≤(2*∏ k∈S,w k)^2:=hR2
    _=4*(∏ k∈S,w k)^2:=by ring
    _≤_:=mul_le_mul_of_nonneg_left hSquare (by norm_num)

/-- A stock F that pays H and obtains a new prime p, while using
only primes below p, must have size Ω(√p). -/
theorem stock_lower {H p F:ℕ} (hH:0<H) (hp:p.Prime) (hp3:3≤p) (hF:0<F)
    (hS:∀r∈H.primeFactors,r<p) (hP:p∣sig H) (hPay:H∣F*sig H):
    p^2≤4*(p-2)*F^2:=by
  let Z:=F*sig H/H
  have hEq:Z*H=F*sig H:=Nat.div_mul_cancel hPay
  have hZ:0<Z:=Nat.pos_of_ne_zero (by
    intro h
    rw [h,zero_mul] at hEq
    exact (Nat.mul_pos hF (sig_pos hH)).ne' hEq.symm)
  have hNo:¬p∣H:=by
    intro hd
    have hMem:p∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hd,hH.ne'⟩
    exact lt_irrefl _ (hS p hMem)
  have hDiv:p∣Z:=by
    have hD:p∣Z*H:=hEq ▸ dvd_mul_of_dvd_right hP F
    exact (hp.dvd_mul.mp hD).resolve_right hNo
  have hLe:p≤Z:=Nat.le_of_dvd hZ hDiv
  have hR:=ratio_bound hH hp hp3 hS
  have hZQ:(Z:ℚ)=(F:ℚ)*((sig H:ℚ)/H):=by
    rw [←mul_div_assoc]
    apply (eq_div_iff (by positivity : (H:ℚ)≠0)).2
    exact_mod_cast hEq
  have hpZ:(p:ℚ)≤Z:=by exact_mod_cast hLe
  have hP2:=pow_le_pow_left₀ (by positivity :0≤(p:ℚ)) hpZ 2
  rw [hZQ,mul_pow] at hP2
  have hBound:(p:ℚ)^2≤4*((p:ℚ)-2)*(F:ℚ)^2:=by
    calc
      _≤(F:ℚ)^2*((sig H:ℚ)/H)^2:=hP2
      _≤(F:ℚ)^2*(4*((p:ℚ)-2)):=mul_le_mul_of_nonneg_left hR (sq_nonneg _)
      _=_:=by ring
  have hCast:(↑(p-2):ℚ)=(p:ℚ)-2:=Nat.cast_sub (by omega)
  rw [←hCast] at hBound
  exact_mod_cast hBound


/-- Hence a fixed stock size cannot give smooth coupons for unbounded
new primes, even if every possible smaller prime and arbitrary power
may be used. -/
theorem prime_lt_four_stock_sq {H p F:ℕ} (hH:0<H) (hp:p.Prime) (hp3:3≤p) (hF:0<F)
    (hS:∀r∈H.primeFactors,r<p) (hP:p∣sig H) (hPay:H∣F*sig H):
    p<4*F^2:=by
  have hB:=stock_lower hH hp hp3 hF hS hP hPay
  have hL:p^2<p*(4*F^2):=by
    calc
      _≤4*(p-2)*F^2:=hB
      _=(p-2)*(4*F^2):=by ring
      _<p*(4*F^2):=Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hp.pos (by decide)) (by positivity)
  by_contra! h
  have hh:=Nat.mul_le_mul_left p h
  rw [←pow_two] at hh
  exact (not_le_of_gt hL) hh

/-- For a safe pair q=2p−1, length-two source stock 2p cannot
supply any p-credit through a bank of primes below p, for p≥17.
This sharpens the fixed-stock obstruction without rank assumptions. -/
theorem safe_pair_no_smooth {H p:ℕ} (hH:0<H) (hp:p.Prime) (hp17:17≤p)
    (hS:∀r∈H.primeFactors,r<p) (hP:p∣sig H):
    ¬H∣(2*p)*sig H:=by
  intro hPay
  have hNo:¬p∣H:=by
    intro hd
    have hMem:p∈H.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp,hd,hH.ne'⟩
    exact lt_irrefl _ (hS p hMem)
  have hC:H.Coprime p:=((hp.coprime_iff_not_dvd).mpr hNo).symm
  have hPay2:H∣2*sig H:=hC.dvd_of_dvd_mul_left (by
    calc
      H∣(2*p)*sig H:=hPay
      _=p*(2*sig H):=by ring)
  have hBound:=prime_lt_four_stock_sq hH hp (by omega) (by decide :0<(2:ℕ)) hS hP hPay2
  omega

#print axioms ratio_bound
#print axioms stock_lower
#print axioms safe_pair_no_smooth
end SmoothCouponLowerBound
