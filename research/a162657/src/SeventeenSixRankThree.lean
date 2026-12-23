import RankThreeCreditDecision
namespace SeventeenSixRankThree
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicBlockWalk RankTwoSaturation Finset
set_option maxHeartbeats 9000000

theorem row_mono {p a b:ℕ} (hp:2≤p) (hab:a≤b):row p a≤row p b:=by
  have hP:(2:ℚ)≤p:=by exact_mod_cast hp
  have hD:0<((p:ℚ)-1)*(p:ℚ)^a:=mul_pos (by linarith) (pow_pos (by linarith) _)
  have hPowers:(p:ℚ)^a≤(p:ℚ)^b:=pow_le_pow_right₀ (by linarith) hab
  have hDen:((p:ℚ)-1)*(p:ℚ)^a≤((p:ℚ)-1)*(p:ℚ)^b:=mul_le_mul_of_nonneg_left hPowers (by linarith)
  have hInv:=one_div_le_one_div_of_le hD hDen
  linarith [row_error (a:=a) hp,row_error (a:=b) hp]

theorem sat_antitone {p q:ℕ} (hp:2≤p) (hpq:p≤q):sat q≤sat p:=by
  have hP:(2:ℚ)≤p:=by exact_mod_cast hp
  have hPQ:(p:ℚ)≤q:=by exact_mod_cast hpq
  unfold sat
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem product_le {x y z X Y Z:ℚ} (hx0:0≤x) (hy0:0≤y) (hz0:0≤z)
    (hx:x≤X) (hy:y≤Y) (hz:z≤Z):x*y*z≤X*Y*Z:=
  mul_le_mul (mul_le_mul hx hy hy0 (hx0.trans hx)) hz hz0
    (mul_nonneg (hx0.trans hx) (hy0.trans hy))

theorem product_lt_first {x y z X Y Z:ℚ} (hx0:0≤x) (hy0:0<y) (hz0:0<z)
    (hx:x<X) (hy:y≤Y) (hz:z≤Z):x*y*z<X*Y*Z:=by
  have hX:0≤X:=hx0.trans hx.le
  calc
    _<X*y*z:=mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hx hy0) hz0
    _≤_:=product_le hX hy0.le hz0.le le_rfl hy hz

theorem forced_prime {a b c r t:ℕ} (hr:r.Prime) (ht:t.Prime)
    (ht2:t≠2) (ht3:t≠3) (ht17:t≠17)
    (hCore:6*G 2 (a+1)*G 3 (b+1)*G r (c+1)=17*2^a*3^b*r^c)
    (h:t∣G 2 (a+1)):r=t:=by
  have hd:t∣17*2^a*3^b*r^c:=by
    rw [←hCore]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 6) _) _
  simp only [Nat.Prime.dvd_mul ht] at hd
  rcases hd with ((h17|h2)|h3)|hr'
  · exact False.elim (ht17 ((Nat.prime_dvd_prime_iff_eq ht (by decide : (17:ℕ).Prime)).mp h17))
  · exact False.elim (ht2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h2)))
  · exact False.elim (ht3 ((Nat.prime_dvd_prime_iff_eq ht (by decide : (3:ℕ).Prime)).mp (ht.dvd_of_dvd_pow h3)))
  · exact ((Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow hr')).symm

/-- No positive exponents on 2,3,r can realize exact ratio 17/6.
The proof uses row inequalities and forced numerator primes, with
no exponent search or arbitrary prime bound. -/
theorem no_ratio {a b c r:ℕ} (hr:r.Prime) (hr5:5≤r)
    (ha:0<a) (hb:0<b) (hc:0<c)
    (hCore:6*G 2 (a+1)*G 3 (b+1)*G r (c+1)=17*2^a*3^b*r^c)
    (hEq:row 2 a*row 3 b*row r c=17/6):False:=by
  have h2P:2≤(2:ℕ):=by decide
  have h3P:2≤(3:ℕ):=by decide
  have hrP:2≤r:=by omega
  have hX:=row_gt_one h2P ha
  have hY:=row_gt_one h3P hb
  have hZ:=row_gt_one hrP hc
  have hX0:0≤row 2 a:=by linarith
  have hY0:0≤row 3 b:=by linarith
  have hZ0:0≤row r c:=by linarith
  have hXU:row 2 a<2:=by simpa only [show sat 2=2 by norm_num [sat]] using row_lt_sat (a:=a) h2P
  have hYU:row 3 b≤3/2:=by simpa only [show sat 3=3/2 by norm_num [sat]] using (row_lt_sat (a:=b) h3P).le
  have hZU:row r c≤5/4:=(row_lt_sat hrP).le.trans (by simpa only [show sat 5=5/4 by norm_num [sat]] using sat_antitone (by decide :2≤5) hr5)
  have hrmin {k:ℕ} (hk:0<c) (hR:r≤k) (hk2:2≤k):1+1/(k:ℚ)≤row r c:=by
    have hM:=row_mono hrP (by omega :1≤c)
    have hrQ:(r:ℚ)≤k:=by exact_mod_cast hR
    have hrPos:0<(r:ℚ):=by positivity
    have hInv:=one_div_le_one_div_of_le hrPos hrQ
    have hOne:row r 1=1+1/(r:ℚ):=by
      unfold row
      simp [G,Finset.sum_range_succ]
      field_simp
      ring
    rw [hOne] at hM
    linarith
  have hA2:a≠1:=by
    intro h
    subst a
    have hR:row 2 1=3/2:=by norm_num [row,G,Finset.sum_range_succ]
    have hU:=product_le hX0 hY0 hZ0 hR.le hYU hZU
    rw [hEq] at hU
    norm_num at hU
  by_cases hA:a≤4
  · have hAA:a=2∨a=3∨a=4:=by omega
    rcases hAA with h|h|h
    · subst a
      have h7:r=7:=forced_prime hr (by decide : (7:ℕ).Prime) (by decide) (by decide) (by decide) hCore (by decide)
      subst r
      have hX2:row 2 2=7/4:=by norm_num [row,G,Finset.sum_range_succ]
      by_cases hb1:b=1
      · subst b
        have hY1:row 3 1=4/3:=by norm_num [row,G,Finset.sum_range_succ]
        have hZ7:row 7 c≤7/6:=by simpa only [show sat 7=7/6 by norm_num [sat]] using (row_lt_sat (p:=7) (a:=c) (by decide)).le
        have hU:=product_le hX0 hY0 hZ0 hX2.le hY1.le hZ7
        rw [hEq] at hU
        norm_num at hU
      · have hY2:13/9≤row 3 b:=by
          have hM:=row_mono h3P (by omega:2≤b)
          norm_num [row,G,Finset.sum_range_succ] at hM ⊢
          exact hM
        have hz1:8/7≤row 7 c:=by
          have hM:=row_mono (by decide :2≤7) (by omega:1≤c)
          norm_num [row,G,Finset.sum_range_succ] at hM ⊢
          exact hM
        have hL:=product_le (by norm_num :0≤(7/4:ℚ)) (by norm_num :0≤(13/9:ℚ)) (by norm_num :0≤(8/7:ℚ)) hX2.ge hY2 hz1
        rw [hEq] at hL
        norm_num at hL
    · subst a
      have h5:r=5:=forced_prime hr (by decide : (5:ℕ).Prime) (by decide) (by decide) (by decide) hCore (by decide)
      subst r
      have hX3:row 2 3=15/8:=by norm_num [row,G,Finset.sum_range_succ]
      have hy1:4/3≤row 3 b:=by
        have hM:=row_mono h3P (by omega:1≤b)
        norm_num [row,G,Finset.sum_range_succ] at hM ⊢
        exact hM
      have hz1:6/5≤row 5 c:=by
        have hM:=row_mono (by decide:2≤5) (by omega:1≤c)
        norm_num [row,G,Finset.sum_range_succ] at hM ⊢
        exact hM
      have hL:=product_le (by norm_num :0≤(15/8:ℚ)) (by norm_num :0≤(4/3:ℚ)) (by norm_num :0≤(6/5:ℚ)) hX3.ge hy1 hz1
      rw [hEq] at hL
      norm_num at hL
    · subst a
      have h31:r=31:=forced_prime hr (by decide : (31:ℕ).Prime) (by decide) (by decide) (by decide) hCore (by decide)
      subst r
      have hX4:row 2 4=31/16:=by norm_num [row,G,Finset.sum_range_succ]
      by_cases hb1:b=1
      · subst b
        have hy1:row 3 1=4/3:=by norm_num [row,G,Finset.sum_range_succ]
        have hzU:row 31 c≤31/30:=by simpa only [show sat 31=31/30 by norm_num [sat]] using (row_lt_sat (p:=31) (a:=c) (by decide)).le
        have hU:=product_le hX0 hY0 hZ0 hX4.le hy1.le hzU
        rw [hEq] at hU
        norm_num at hU
      · have hY2:13/9≤row 3 b:=by
          have hM:=row_mono h3P (by omega:2≤b)
          norm_num [row,G,Finset.sum_range_succ] at hM ⊢
          exact hM
        have hz1:32/31≤row 31 c:=by
          have hM:=row_mono (by decide:2≤31) (by omega:1≤c)
          norm_num [row,G,Finset.sum_range_succ] at hM ⊢
          exact hM
        have hL:=product_le (by norm_num :0≤(31/16:ℚ)) (by norm_num :0≤(13/9:ℚ)) (by norm_num :0≤(32/31:ℚ)) hX4.ge hY2 hz1
        rw [hEq] at hL
        norm_num at hL
  · have hX5:63/32≤row 2 a:=by
      have hM:=row_mono h2P (by omega:5≤a)
      norm_num [row,G,Finset.sum_range_succ] at hM ⊢
      exact hM
    have hb1:b=1:=by
      by_contra! hn
      have hY2:13/9≤row 3 b:=by
        have hM:=row_mono h3P (by omega:2≤b)
        norm_num [row,G,Finset.sum_range_succ] at hM ⊢
        exact hM
      have hL:=product_le (by norm_num :0≤(63/32:ℚ)) (by norm_num :0≤(13/9:ℚ)) zero_le_one hX5 hY2 hZ.le
      rw [hEq] at hL
      norm_num at hL
    subst b
    have hYr:row 3 1=4/3:=by norm_num [row,G,Finset.sum_range_succ]
    have hr17:r<17:=by
      by_contra! hn
      have hZU17:row r c≤17/16:=(row_lt_sat hrP).le.trans (by simpa only [show sat 17=17/16 by norm_num [sat]] using sat_antitone (by decide :2≤17) hn)
      have hU:=product_lt_first hX0 (by linarith :0<row 3 1) (by linarith :0<row r c) hXU hYr.le hZU17
      rw [hEq] at hU
      norm_num at hU
    have hr11:11<r:=by
      by_contra! hn
      have hz1:12/11≤row r c:=by
        have hh:=hrmin hc hn (by decide :2≤11)
        norm_num at hh
        exact hh
      have hL:=product_le (by norm_num :0≤(63/32:ℚ)) (by norm_num :0≤(4/3:ℚ)) (by norm_num :0≤(12/11:ℚ)) hX5 hYr.ge hz1
      rw [hEq] at hL
      norm_num at hL
    have hr13:r=13:=by interval_cases r <;> first | rfl | exact False.elim ((by decide : ¬Nat.Prime _) hr)
    subst r
    have ha5:a=5:=by
      by_contra! hn
      have hx6:127/64≤row 2 a:=by
        have hM:=row_mono h2P (by omega:6≤a)
        norm_num [row,G,Finset.sum_range_succ] at hM ⊢
        exact hM
      have hz1:14/13≤row 13 c:=by
        have hM:=row_mono (by decide:2≤13) (by omega:1≤c)
        norm_num [row,G,Finset.sum_range_succ] at hM ⊢
        exact hM
      have hL:=product_le (by norm_num :0≤(127/64:ℚ)) (by norm_num :0≤(4/3:ℚ)) (by norm_num :0≤(14/13:ℚ)) hx6 hYr.ge hz1
      rw [hEq] at hL
      norm_num at hL
    subst a
    have h7:(13:ℕ)=7:=forced_prime hr (by decide : (7:ℕ).Prime) (by decide) (by decide) (by decide) hCore (by decide)
    omega

#print axioms no_ratio
end SeventeenSixRankThree
