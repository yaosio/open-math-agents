import RankThreeSaturationHigh
namespace RankThreeSaturationLinear
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open RankThreeSaturationHigh
set_option maxHeartbeats 14000000

theorem val_mono {p X Y:ℕ} (hX:0<X) (hY:0<Y) (hD:X∣Y):v p X≤v p Y:=
  (Nat.factorization_le_iff_dvd hX.ne' hY.ne').mpr hD p

theorem ordpow_le {p x:ℕ} (hp:p.Prime) (hx:0<x):p^(v p x)≤x:=
  Nat.le_of_dvd hx ((hp.pow_dvd_iff_le_factorization hx.ne').mpr (le_refl _))

/-- The two exact saturation length valuations have only
linear-in-length prime-power budgets by LTE. -/
theorem dyadic_budget {r b:ℕ} (hr:r.Prime) (hr2:r≠2) (hb:0<b):
    2^(v 2 (r^b-1))≤r^2*b:=by
  have hRO:¬2∣r:=(Nat.prime_two.coprime_iff_not_dvd).mp ((Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2))
  have hX:0<r^b-1:=Nat.sub_pos_of_lt (Nat.one_lt_pow hb.ne' hr.one_lt)
  have hY:0<r^(b*2)-1:=Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hr.one_lt)
  have hD:r^b-1∣r^(b*2)-1:=by
    rw [pow_mul,←G_sub_one (r^b) 2 (pow_pos hr.pos b)]
    exact dvd_mul_right _ _
  have hLTE:=padicValNat.pow_two_sub_one hr.one_lt hRO (by omega :b*2≠0) (even_iff_two_dvd.mpr (dvd_mul_left 2 b))
  rw [←val_eq_padic Nat.prime_two hY.ne',←val_eq_padic Nat.prime_two (Nat.succ_ne_zero r),
      ←val_eq_padic Nat.prime_two (Nat.sub_ne_zero_of_lt hr.one_lt),←val_eq_padic Nat.prime_two (by omega :b*2≠0)] at hLTE
  change v 2 (r^(b*2)-1)+1=v 2 (r+1)+v 2 (r-1)+v 2 (b*2) at hLTE
  rw [v_mul hb (by decide :0<(2:ℕ)),show v 2 2=1 from Nat.prime_two.factorization_self] at hLTE
  have hCap:v 2 (r^b-1)≤v 2 (r+1)+v 2 (r-1)+v 2 b:=by have hh:=val_mono (p:=2) hX hY hD;omega
  calc
    2^(v 2 (r^b-1))≤2^(v 2 (r+1)+v 2 (r-1)+v 2 b):=Nat.pow_le_pow_right (by decide) hCap
    _=2^(v 2 ((r+1)*(r-1)))*2^(v 2 b):=by rw [v_mul (Nat.succ_pos r) (Nat.sub_pos_of_lt hr.one_lt),pow_add]
    _≤((r+1)*(r-1))*b:=Nat.mul_le_mul (ordpow_le Nat.prime_two (Nat.mul_pos (Nat.succ_pos r) (Nat.sub_pos_of_lt hr.one_lt))) (ordpow_le Nat.prime_two hb)
    _≤r^2*b:=Nat.mul_le_mul_right _ (by
      zify [show 1≤r by omega]
      nlinarith)

theorem odd_budget {r a:ℕ} (hr:r.Prime) (hr2:r≠2) (ha:0<a):
    r^(v r (2^a-1))≤2^(r-1)*a:=by
  have hr1:0<r-1:=Nat.sub_pos_of_lt hr.one_lt
  have hX:1<(2:ℕ)^(r-1):=Nat.one_lt_pow hr1.ne' (by decide)
  have hD:=natural_fermat hr (by decide :0<(2:ℕ))
    (fun h=>hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  have hNo:¬r∣(2:ℕ)^(r-1):=fun h=>hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  have hLTE:=lte_pow_sub_one hr (hr.odd_of_ne_two hr2) hX hD hNo ha.ne'
  change v r (((2:ℕ)^(r-1))^a-1)=v r (2^(r-1)-1)+v r a at hLTE
  have hPay:2^a-1∣((2:ℕ)^(r-1))^a-1:=by
    rw [←pow_mul,mul_comm (r-1) a,pow_mul,←G_sub_one (2^a) (r-1) (pow_pos (by decide :0<(2:ℕ)) a)]
    exact dvd_mul_right _ _
  have hX0:0<(2:ℕ)^a-1:=Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' (by decide))
  have hY0:0<((2:ℕ)^(r-1))^a-1:=Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' hX)
  have hCap:v r (2^a-1)≤v r (2^(r-1)-1)+v r a:=by have hh:=val_mono (p:=r) hX0 hY0 hPay;omega
  calc
    r^(v r (2^a-1))≤r^(v r (2^(r-1)-1)+v r a):=Nat.pow_le_pow_right hr.pos hCap
    _=r^(v r (2^(r-1)-1))*r^(v r a):=by rw [pow_add]
    _≤(2^(r-1)-1)*a:=Nat.mul_le_mul (ordpow_le hr (Nat.sub_pos_of_lt hX)) (ordpow_le hr ha)
    _≤2^(r-1)*a:=Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem linear_core {A B s:ℕ} (hA:4≤A) (hB:4≤B) (h:Core A B s 1):
    (A+B-1)*(s+1)=A*B:=by
  unfold Core at h
  have hG:G s 2=s+1:=by simp [G,Finset.sum_range_succ];ring
  rw [hG,pow_one] at h
  zify [show 1≤A by omega,show 1≤B by omega,show 1≤A+B by omega] at h ⊢
  nlinarith

theorem cube_le_two_pow {n:ℕ} (hn:10≤n):n^3≤2^n:=by
  obtain ⟨k,hk⟩:∃k:ℕ,n=k+10:=⟨n-10,by omega⟩
  rw [hk]
  clear hk hn
  induction k with
  | zero=>decide
  | succ k ih =>
    have hPoly:(k+10+1)^3≤2*(k+10)^3:=by nlinarith [Nat.zero_le (k^3),Nat.zero_le (k^2)]
    calc
      (k+1+10)^3=(k+10+1)^3:=by ring
      _≤2*(k+10)^3:=hPoly
      _≤2*2^(k+10):=Nat.mul_le_mul_left _ ih
      _=2^(k+1+10):=by rw [show k+1+10=k+10+1 by omega,pow_succ];ring

/-- For c=1 exact saturation, the sum of the two saturated
lengths is a 2,r-smooth number with only polynomial size in
their exponents. Consequently both exponents are bounded by an
explicit constant depending solely on r. -/
theorem linear_exponent_cap {r u w s:ℕ} (hr:r.Prime) (hr2:r≠2)
    (hu:2≤u) (hv:2≤w) (h:Core (2^u) (r^w) s 1):
    max u w≤max 9 (r^2*2^(r-1)):=by
  let A:=2^u
  let B:=r^w
  let D:=A+B-1
  have hA:4≤A:=by simpa [A] using Nat.pow_le_pow_right (by decide :0<(2:ℕ)) hu
  have hB:4≤B:=by
    have hh:=Nat.pow_le_pow_right hr.pos hv
    have hh2:=Nat.pow_le_pow_left hr.two_le 2
    exact hh2.trans hh
  have hD:0<D:=by unfold D;omega
  have hAB:D*(s+1)=A*B:=linear_core hA hB h
  have hDiv:D∣A*B:=⟨s+1,hAB.symm⟩
  let i:=v 2 D
  let j:=v r D
  have hA0:0<A:=pow_pos (by decide) _
  have hB0:0<B:=pow_pos hr.pos _
  have hC:(2:ℕ).Coprime r:=(Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm hr2)
  have hiD:2^i∣D:=Nat.ordProj_dvd _ _
  have hjD:r^j∣D:=Nat.ordProj_dvd _ _
  have hiA:2^i∣A:=(hC.pow_right w |>.pow_left i).dvd_of_dvd_mul_right (hiD.trans hDiv)
  have hjB:r^j∣B:=(hC.symm.pow_right u |>.pow_left j).dvd_of_dvd_mul_left (hjD.trans hDiv)
  have hiBM:2^i∣B-1:=by
    have hh:=Nat.dvd_sub hiD hiA
    rwa [show D-A=B-1 by unfold D;omega] at hh
  have hjAM:r^j∣A-1:=by
    have hh:=Nat.dvd_sub hjD hjB
    rwa [show D-B=A-1 by unfold D;omega] at hh
  have hi: i≤v 2 (B-1):=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega :B-1≠0)).mp hiBM
  have hj: j≤v r (A-1):=(hr.pow_dvd_iff_le_factorization (by omega :A-1≠0)).mp hjAM
  have hDeq:D=2^i*r^j:=by
    apply Nat.eq_of_factorization_eq hD.ne' (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hr.pos _)).ne'
    intro p
    change v p D=v p (2^i*r^j)
    rw [v_mul (pow_pos (by decide) _) (pow_pos hr.pos _),v_qpow Nat.prime_two,v_qpow hr]
    by_cases h2:p=2
    · subst p;simp [i,Ne.symm hr2]
    by_cases hR:p=r
    · subst p;simp [j,hr2]
    have hZero:v p D=0:=by
      by_cases hp:p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hh
        rcases hp.dvd_mul.mp (hh.trans hDiv) with h|h
        · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
        · exact hR ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h))
      · exact Nat.factorization_eq_zero_of_not_prime _ hp
    rw [hZero,if_neg h2,if_neg hR,zero_add]
  have hiCap:2^i≤r^2*w:=(Nat.pow_le_pow_right (by decide) hi).trans (dyadic_budget hr hr2 (by omega))
  have hjCap:r^j≤2^(r-1)*u:=(Nat.pow_le_pow_right hr.pos hj).trans (odd_budget hr hr2 (by omega))
  let C:=r^2*2^(r-1)
  let N:=max u w
  have hDcap:D≤C*N^2:=by
    rw [hDeq]
    have hp:=Nat.mul_le_mul hiCap hjCap
    have hN:u*w≤N^2:=by rw [pow_two];exact Nat.mul_le_mul (by unfold N;omega) (by unfold N;omega)
    calc
      _≤(r^2*w)*(2^(r-1)*u):=hp
      _=C*(u*w):=by unfold C;ring
      _≤_:=Nat.mul_le_mul_left _ hN
  have hDL:2^N≤D:=by
    rcases le_total u w with hL|hL
    · unfold N;rw [max_eq_right hL]
      exact (Nat.pow_le_pow_left hr.two_le _).trans (by unfold D;omega)
    · unfold N;rw [max_eq_left hL];unfold D;omega
  by_contra! hNo
  have hN10:10≤N:=by change max 9 C<N at hNo;omega
  have hN3:=cube_le_two_pow hN10
  have hN2:0<N^2:=pow_pos (by omega) _
  have hNcap:N≤C:=by
    apply Nat.le_of_mul_le_mul_left _ hN2
    have hh:=hN3.trans (hDL.trans hDcap)
    simpa [pow_succ,mul_comm] using hh
  unfold N C at hNcap
  omega

#print axioms linear_exponent_cap
end RankThreeSaturationLinear
