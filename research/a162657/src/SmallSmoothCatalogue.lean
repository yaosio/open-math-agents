import SmoothStockCoupon
namespace SmallSmoothCatalogue
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000
theorem den_of_exact {H g d A:ℕ} (hh:0<H) (hg:0<g) (h1:H=g*d) (h2:sig H=g*A) (hc:d.Coprime A):Den H=d:=by
  unfold Den
  rw [den_gcd hh,h2,h1,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  exact Nat.mul_div_cancel_left d hg
def H_p13_d4:ℕ:=2^3*3^2*5
theorem sig_p13_d4:sig H_p13_d4=1170:=by
  unfold H_p13_d4
  rw [sigmul (show (2^3*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^3:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 3).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d4:0<H_p13_d4:=by norm_num [H_p13_d4]
theorem cop_p13_d4:H_p13_d4.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d4=2*2*2*3*3*5 by norm_num [H_p13_d4]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_5:¬(13:ℕ)∣5:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_5,or_self,not_false_eq_true]
theorem credit_p13_d4:v 13 (sig H_p13_d4)=1:=by
  rw [sig_p13_d4,show (1170:ℕ)=13*90 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<90),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 90=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d4:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d4*sig H_p13_d4:=by
  intro r hr hlt
  rw [sig_p13_d4,show H_p13_d4*1170=2*2*2*2*3*3*3*3*5*5*13 by norm_num [H_p13_d4]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_13,or_self,not_false_eq_true]
theorem den_p13_d4:Den H_p13_d4=4:=den_of_exact pos_p13_d4 (by norm_num :0<90) (by norm_num [H_p13_d4] : H_p13_d4=90*4) (by rw [sig_p13_d4] : sig H_p13_d4=90*13) (by decide)
theorem family_p13_d4 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:4∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d4) (by decide) hq hpq ha hb pos_p13_d4 cop_p13_d4 credit_p13_d4 smooth_p13_d4 (by rwa [den_p13_d4])
#print axioms family_p13_d4
def H_p13_d5:ℕ:=2*3^2*5
theorem sig_p13_d5:sig H_p13_d5=234:=by
  unfold H_p13_d5
  rw [sigmul (show (2*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 1).pow_right 2)),
    sigprime (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d5:0<H_p13_d5:=by norm_num [H_p13_d5]
theorem cop_p13_d5:H_p13_d5.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d5=2*3*3*5 by norm_num [H_p13_d5]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_5:¬(13:ℕ)∣5:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_5,or_self,not_false_eq_true]
theorem credit_p13_d5:v 13 (sig H_p13_d5)=1:=by
  rw [sig_p13_d5,show (234:ℕ)=13*18 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<18),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 18=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d5:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d5*sig H_p13_d5:=by
  intro r hr hlt
  rw [sig_p13_d5,show H_p13_d5*234=2*2*3*3*3*3*5*13 by norm_num [H_p13_d5]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_13,or_self,not_false_eq_true]
theorem den_p13_d5:Den H_p13_d5=5:=den_of_exact pos_p13_d5 (by norm_num :0<18) (by norm_num [H_p13_d5] : H_p13_d5=18*5) (by rw [sig_p13_d5] : sig H_p13_d5=18*13) (by decide)
theorem family_p13_d5 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:5∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d5) (by decide) hq hpq ha hb pos_p13_d5 cop_p13_d5 credit_p13_d5 smooth_p13_d5 (by rwa [den_p13_d5])
#print axioms family_p13_d5
def H_p13_d6:ℕ:=2*3^2
theorem sig_p13_d6:sig H_p13_d6=39:=by
  unfold H_p13_d6
  rw [sigmul (show (2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 1).pow_right 2)),
    sigprime (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d6:0<H_p13_d6:=by norm_num [H_p13_d6]
theorem cop_p13_d6:H_p13_d6.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d6=2*3*3 by norm_num [H_p13_d6]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,or_self,not_false_eq_true]
theorem credit_p13_d6:v 13 (sig H_p13_d6)=1:=by
  rw [sig_p13_d6,show (39:ℕ)=13*3 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<3),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 3=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d6:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d6*sig H_p13_d6:=by
  intro r hr hlt
  rw [sig_p13_d6,show H_p13_d6*39=2*3*3*3*13 by norm_num [H_p13_d6]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_13,or_self,not_false_eq_true]
theorem den_p13_d6:Den H_p13_d6=6:=den_of_exact pos_p13_d6 (by norm_num :0<3) (by norm_num [H_p13_d6] : H_p13_d6=3*6) (by rw [sig_p13_d6] : sig H_p13_d6=3*13) (by decide)
theorem family_p13_d6 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:6∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d6) (by decide) hq hpq ha hb pos_p13_d6 cop_p13_d6 credit_p13_d6 smooth_p13_d6 (by rwa [den_p13_d6])
#print axioms family_p13_d6
def H_p13_d7:ℕ:=2^3*3^2*5*7
theorem sig_p13_d7:sig H_p13_d7=9360:=by
  unfold H_p13_d7
  rw [sigmul (show (2^3*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^3*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^3:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 3).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d7:0<H_p13_d7:=by norm_num [H_p13_d7]
theorem cop_p13_d7:H_p13_d7.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d7=2*2*2*3*3*5*7 by norm_num [H_p13_d7]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_5:¬(13:ℕ)∣5:=by decide
  have h_7:¬(13:ℕ)∣7:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_5,h_7,or_self,not_false_eq_true]
theorem credit_p13_d7:v 13 (sig H_p13_d7)=1:=by
  rw [sig_p13_d7,show (9360:ℕ)=13*720 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<720),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 720=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d7:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d7*sig H_p13_d7:=by
  intro r hr hlt
  rw [sig_p13_d7,show H_p13_d7*9360=2*2*2*2*2*2*2*3*3*3*3*5*5*7*13 by norm_num [H_p13_d7]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,or_self,not_false_eq_true]
theorem den_p13_d7:Den H_p13_d7=7:=den_of_exact pos_p13_d7 (by norm_num :0<360) (by norm_num [H_p13_d7] : H_p13_d7=360*7) (by rw [sig_p13_d7] : sig H_p13_d7=360*26) (by decide)
theorem family_p13_d7 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:7∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d7) (by decide) hq hpq ha hb pos_p13_d7 cop_p13_d7 credit_p13_d7 smooth_p13_d7 (by rwa [den_p13_d7])
#print axioms family_p13_d7
def H_p13_d9:ℕ:=3^2
theorem sig_p13_d9:sig H_p13_d9=13:=by
  unfold H_p13_d9
  rw [gpow (by decide : (3:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d9:0<H_p13_d9:=by norm_num [H_p13_d9]
theorem cop_p13_d9:H_p13_d9.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d9=3*3 by norm_num [H_p13_d9]]
  have h_3:¬(13:ℕ)∣3:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_3,or_self,not_false_eq_true]
theorem credit_p13_d9:v 13 (sig H_p13_d9)=1:=by
  rw [sig_p13_d9,show (13:ℕ)=13*1 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<1),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 1=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d9:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d9*sig H_p13_d9:=by
  intro r hr hlt
  rw [sig_p13_d9,show H_p13_d9*13=3*3*13 by norm_num [H_p13_d9]]
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_3,h_13,or_self,not_false_eq_true]
theorem den_p13_d9:Den H_p13_d9=9:=den_of_exact pos_p13_d9 (by norm_num :0<1) (by norm_num [H_p13_d9] : H_p13_d9=1*9) (by rw [sig_p13_d9] : sig H_p13_d9=1*13) (by decide)
theorem family_p13_d9 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:9∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d9) (by decide) hq hpq ha hb pos_p13_d9 cop_p13_d9 credit_p13_d9 smooth_p13_d9 (by rwa [den_p13_d9])
#print axioms family_p13_d9
def H_p13_d10:ℕ:=2^5*3^2*5*7
theorem sig_p13_d10:sig H_p13_d10=39312:=by
  unfold H_p13_d10
  rw [sigmul (show (2^5*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^5*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^5:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 5).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d10:0<H_p13_d10:=by norm_num [H_p13_d10]
theorem cop_p13_d10:H_p13_d10.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d10=2*2*2*2*2*3*3*5*7 by norm_num [H_p13_d10]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_5:¬(13:ℕ)∣5:=by decide
  have h_7:¬(13:ℕ)∣7:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_5,h_7,or_self,not_false_eq_true]
theorem credit_p13_d10:v 13 (sig H_p13_d10)=1:=by
  rw [sig_p13_d10,show (39312:ℕ)=13*3024 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<3024),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 3024=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d10:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d10*sig H_p13_d10:=by
  intro r hr hlt
  rw [sig_p13_d10,show H_p13_d10*39312=2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*7*7*13 by norm_num [H_p13_d10]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,or_self,not_false_eq_true]
theorem den_p13_d10:Den H_p13_d10=10:=den_of_exact pos_p13_d10 (by norm_num :0<1008) (by norm_num [H_p13_d10] : H_p13_d10=1008*10) (by rw [sig_p13_d10] : sig H_p13_d10=1008*39) (by decide)
theorem family_p13_d10 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:10∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d10) (by decide) hq hpq ha hb pos_p13_d10 cop_p13_d10 credit_p13_d10 smooth_p13_d10 (by rwa [den_p13_d10])
#print axioms family_p13_d10
def H_p13_d11:ℕ:=2*3^2*11
theorem sig_p13_d11:sig H_p13_d11=468:=by
  unfold H_p13_d11
  rw [sigmul (show (2*3^2:ℕ).Coprime (11) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 2).pow_right 1)),
    sigmul (show (2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 1).pow_right 2)),
    sigprime (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d11:0<H_p13_d11:=by norm_num [H_p13_d11]
theorem cop_p13_d11:H_p13_d11.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d11=2*3*3*11 by norm_num [H_p13_d11]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_11:¬(13:ℕ)∣11:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_11,or_self,not_false_eq_true]
theorem credit_p13_d11:v 13 (sig H_p13_d11)=1:=by
  rw [sig_p13_d11,show (468:ℕ)=13*36 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<36),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 36=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p13_d11:∀r:ℕ,r.Prime→13<r→¬r∣H_p13_d11*sig H_p13_d11:=by
  intro r hr hlt
  rw [sig_p13_d11,show H_p13_d11*468=2*2*2*3*3*3*3*11*13 by norm_num [H_p13_d11]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_11,h_13,or_self,not_false_eq_true]
theorem den_p13_d11:Den H_p13_d11=11:=den_of_exact pos_p13_d11 (by norm_num :0<18) (by norm_num [H_p13_d11] : H_p13_d11=18*11) (by rw [sig_p13_d11] : sig H_p13_d11=18*26) (by decide)
theorem family_p13_d11 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b) (hPay:11∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p13_d11) (by decide) hq hpq ha hb pos_p13_d11 cop_p13_d11 credit_p13_d11 smooth_p13_d11 (by rwa [den_p13_d11])
#print axioms family_p13_d11
def H_p17_d4:ℕ:=2^7*3^2*5*7*13
theorem sig_p17_d4:sig H_p17_d4=2227680:=by
  unfold H_p17_d4
  rw [sigmul (show (2^7*3^2*5*7:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^7:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 7).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p17_d4:0<H_p17_d4:=by norm_num [H_p17_d4]
theorem cop_p17_d4:H_p17_d4.Coprime 17:=by
  apply ((by decide : (17:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p17_d4=2*2*2*2*2*2*2*3*3*5*7*13 by norm_num [H_p17_d4]]
  have h_2:¬(17:ℕ)∣2:=by decide
  have h_3:¬(17:ℕ)∣3:=by decide
  have h_5:¬(17:ℕ)∣5:=by decide
  have h_7:¬(17:ℕ)∣7:=by decide
  have h_13:¬(17:ℕ)∣13:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (17:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,or_self,not_false_eq_true]
theorem credit_p17_d4:v 17 (sig H_p17_d4)=1:=by
  rw [sig_p17_d4,show (2227680:ℕ)=17*131040 by norm_num,v_mul (by norm_num :0<17) (by norm_num :0<131040),show v 17 17=1 from (by decide : (17:ℕ).Prime).factorization_self,show v 17 131040=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p17_d4:∀r:ℕ,r.Prime→17<r→¬r∣H_p17_d4*sig H_p17_d4:=by
  intro r hr hlt
  rw [sig_p17_d4,show H_p17_d4*2227680=2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*5*5*7*7*13*13*17 by norm_num [H_p17_d4]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_17,or_self,not_false_eq_true]
theorem den_p17_d4:Den H_p17_d4=4:=den_of_exact pos_p17_d4 (by norm_num :0<131040) (by norm_num [H_p17_d4] : H_p17_d4=131040*4) (by rw [sig_p17_d4] : sig H_p17_d4=131040*17) (by decide)
theorem family_p17_d4 {q a b:ℕ} (hq:q.Prime) (hpq:17<q) (ha:0<a) (hb:0<b) (hPay:4∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=17^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p17_d4) (by decide) hq hpq ha hb pos_p17_d4 cop_p17_d4 credit_p17_d4 smooth_p17_d4 (by rwa [den_p17_d4])
#print axioms family_p17_d4
def H_p17_d11:ℕ:=2^7*3^2*5*7*11*13
theorem sig_p17_d11:sig H_p17_d11=26732160:=by
  unfold H_p17_d11
  rw [sigmul (show (2^7*3^2*5*7*11:ℕ).Coprime (13) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2*5*7:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^7:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 7).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p17_d11:0<H_p17_d11:=by norm_num [H_p17_d11]
theorem cop_p17_d11:H_p17_d11.Coprime 17:=by
  apply ((by decide : (17:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p17_d11=2*2*2*2*2*2*2*3*3*5*7*11*13 by norm_num [H_p17_d11]]
  have h_2:¬(17:ℕ)∣2:=by decide
  have h_3:¬(17:ℕ)∣3:=by decide
  have h_5:¬(17:ℕ)∣5:=by decide
  have h_7:¬(17:ℕ)∣7:=by decide
  have h_11:¬(17:ℕ)∣11:=by decide
  have h_13:¬(17:ℕ)∣13:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (17:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_13,or_self,not_false_eq_true]
theorem credit_p17_d11:v 17 (sig H_p17_d11)=1:=by
  rw [sig_p17_d11,show (26732160:ℕ)=17*1572480 by norm_num,v_mul (by norm_num :0<17) (by norm_num :0<1572480),show v 17 17=1 from (by decide : (17:ℕ).Prime).factorization_self,show v 17 1572480=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p17_d11:∀r:ℕ,r.Prime→17<r→¬r∣H_p17_d11*sig H_p17_d11:=by
  intro r hr hlt
  rw [sig_p17_d11,show H_p17_d11*26732160=2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*5*7*7*11*13*13*17 by norm_num [H_p17_d11]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_13,h_17,or_self,not_false_eq_true]
theorem den_p17_d11:Den H_p17_d11=11:=den_of_exact pos_p17_d11 (by norm_num :0<524160) (by norm_num [H_p17_d11] : H_p17_d11=524160*11) (by rw [sig_p17_d11] : sig H_p17_d11=524160*51) (by decide)
theorem family_p17_d11 {q a b:ℕ} (hq:q.Prime) (hpq:17<q) (ha:0<a) (hb:0<b) (hPay:11∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=17^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p17_d11) (by decide) hq hpq ha hb pos_p17_d11 cop_p17_d11 credit_p17_d11 smooth_p17_d11 (by rwa [den_p17_d11])
#print axioms family_p17_d11
def H_p19_d4:ℕ:=2^7*3^4*5*7*11^2*17
theorem sig_p19_d4:sig H_p19_d4=3545609760:=by
  unfold H_p19_d4
  rw [sigmul (show (2^7*3^4*5*7*11^2:ℕ).Coprime (17) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (2:ℕ)≠17)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (3:ℕ)≠17)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (5:ℕ)≠17)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (7:ℕ)≠17)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (11:ℕ)≠17)).pow_left 2).pow_right 1)),
    sigmul (show (2^7*3^4*5*7:ℕ).Coprime (11^2) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 7).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 4).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 2)),
    sigmul (show (2^7*3^4*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^4:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 4).pow_right 1)),
    sigmul (show (2^7:ℕ).Coprime (3^4) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 7).pow_right 4)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    gpow (by decide : (11:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d4:0<H_p19_d4:=by norm_num [H_p19_d4]
theorem cop_p19_d4:H_p19_d4.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d4=2*2*2*2*2*2*2*3*3*3*3*5*7*11*11*17 by norm_num [H_p19_d4]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_5:¬(19:ℕ)∣5:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  have h_11:¬(19:ℕ)∣11:=by decide
  have h_17:¬(19:ℕ)∣17:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_17,or_self,not_false_eq_true]
theorem credit_p19_d4:v 19 (sig H_p19_d4)=1:=by
  rw [sig_p19_d4,show (3545609760:ℕ)=19*186611040 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<186611040),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 186611040=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d4:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d4*sig H_p19_d4:=by
  intro r hr hlt
  rw [sig_p19_d4,show H_p19_d4*3545609760=2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*5*5*7*7*11*11*11*11*17*17*19 by norm_num [H_p19_d4]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_17,h_19,or_self,not_false_eq_true]
theorem den_p19_d4:Den H_p19_d4=4:=den_of_exact pos_p19_d4 (by norm_num :0<186611040) (by norm_num [H_p19_d4] : H_p19_d4=186611040*4) (by rw [sig_p19_d4] : sig H_p19_d4=186611040*19) (by decide)
theorem family_p19_d4 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:4∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d4) (by decide) hq hpq ha hb pos_p19_d4 cop_p19_d4 credit_p19_d4 smooth_p19_d4 (by rwa [den_p19_d4])
#print axioms family_p19_d4
def H_p19_d5:ℕ:=2^2*3^2*5*7^2*13
theorem sig_p19_d5:sig H_p19_d5=435708:=by
  unfold H_p19_d5
  rw [sigmul (show (2^2*3^2*5*7^2:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)),
    sigmul (show (2^2*3^2*5:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 2)),
    sigmul (show (2^2*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 2).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d5:0<H_p19_d5:=by norm_num [H_p19_d5]
theorem cop_p19_d5:H_p19_d5.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d5=2*2*3*3*5*7*7*13 by norm_num [H_p19_d5]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_5:¬(19:ℕ)∣5:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  have h_13:¬(19:ℕ)∣13:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,or_self,not_false_eq_true]
theorem credit_p19_d5:v 19 (sig H_p19_d5)=1:=by
  rw [sig_p19_d5,show (435708:ℕ)=19*22932 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<22932),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 22932=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d5:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d5*sig H_p19_d5:=by
  intro r hr hlt
  rw [sig_p19_d5,show H_p19_d5*435708=2*2*2*2*3*3*3*3*5*7*7*7*7*13*13*19 by norm_num [H_p19_d5]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_19,or_self,not_false_eq_true]
theorem den_p19_d5:Den H_p19_d5=5:=den_of_exact pos_p19_d5 (by norm_num :0<22932) (by norm_num [H_p19_d5] : H_p19_d5=22932*5) (by rw [sig_p19_d5] : sig H_p19_d5=22932*19) (by decide)
theorem family_p19_d5 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:5∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d5) (by decide) hq hpq ha hb pos_p19_d5 cop_p19_d5 credit_p19_d5 smooth_p19_d5 (by rwa [den_p19_d5])
#print axioms family_p19_d5
def H_p19_d6:ℕ:=2^2*3^2*7^2*13
theorem sig_p19_d6:sig H_p19_d6=72618:=by
  unfold H_p19_d6
  rw [sigmul (show (2^2*3^2*7^2:ℕ).Coprime (13) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)),
    sigmul (show (2^2*3^2:ℕ).Coprime (7^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 2)),
    sigmul (show (2^2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 2).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d6:0<H_p19_d6:=by norm_num [H_p19_d6]
theorem cop_p19_d6:H_p19_d6.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d6=2*2*3*3*7*7*13 by norm_num [H_p19_d6]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  have h_13:¬(19:ℕ)∣13:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_7,h_13,or_self,not_false_eq_true]
theorem credit_p19_d6:v 19 (sig H_p19_d6)=1:=by
  rw [sig_p19_d6,show (72618:ℕ)=19*3822 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<3822),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 3822=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d6:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d6*sig H_p19_d6:=by
  intro r hr hlt
  rw [sig_p19_d6,show H_p19_d6*72618=2*2*2*3*3*3*7*7*7*7*13*13*19 by norm_num [H_p19_d6]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_7,h_13,h_19,or_self,not_false_eq_true]
theorem den_p19_d6:Den H_p19_d6=6:=den_of_exact pos_p19_d6 (by norm_num :0<3822) (by norm_num [H_p19_d6] : H_p19_d6=3822*6) (by rw [sig_p19_d6] : sig H_p19_d6=3822*19) (by decide)
theorem family_p19_d6 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:6∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d6) (by decide) hq hpq ha hb pos_p19_d6 cop_p19_d6 credit_p19_d6 smooth_p19_d6 (by rwa [den_p19_d6])
#print axioms family_p19_d6
def H_p19_d7:ℕ:=2^2*3*7^2
theorem sig_p19_d7:sig H_p19_d7=1596:=by
  unfold H_p19_d7
  rw [sigmul (show (2^2*3:ℕ).Coprime (7^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 1).pow_right 2)),
    sigmul (show (2^2:ℕ).Coprime (3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 2).pow_right 1)),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d7:0<H_p19_d7:=by norm_num [H_p19_d7]
theorem cop_p19_d7:H_p19_d7.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d7=2*2*3*7*7 by norm_num [H_p19_d7]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_7,or_self,not_false_eq_true]
theorem credit_p19_d7:v 19 (sig H_p19_d7)=1:=by
  rw [sig_p19_d7,show (1596:ℕ)=19*84 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<84),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 84=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d7:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d7*sig H_p19_d7:=by
  intro r hr hlt
  rw [sig_p19_d7,show H_p19_d7*1596=2*2*2*2*3*3*7*7*7*19 by norm_num [H_p19_d7]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_7,h_19,or_self,not_false_eq_true]
theorem den_p19_d7:Den H_p19_d7=7:=den_of_exact pos_p19_d7 (by norm_num :0<84) (by norm_num [H_p19_d7] : H_p19_d7=84*7) (by rw [sig_p19_d7] : sig H_p19_d7=84*19) (by decide)
theorem family_p19_d7 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:7∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d7) (by decide) hq hpq ha hb pos_p19_d7 cop_p19_d7 credit_p19_d7 smooth_p19_d7 (by rwa [den_p19_d7])
#print axioms family_p19_d7
def H_p19_d9:ℕ:=2^3*3^4*5*7*11^2
theorem sig_p19_d9:sig H_p19_d9=11586960:=by
  unfold H_p19_d9
  rw [sigmul (show (2^3*3^4*5*7:ℕ).Coprime (11^2) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 3).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 4).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 2)),
    sigmul (show (2^3*3^4*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^3*3^4:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 4).pow_right 1)),
    sigmul (show (2^3:ℕ).Coprime (3^4) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 3).pow_right 4)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    gpow (by decide : (11:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d9:0<H_p19_d9:=by norm_num [H_p19_d9]
theorem cop_p19_d9:H_p19_d9.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d9=2*2*2*3*3*3*3*5*7*11*11 by norm_num [H_p19_d9]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_5:¬(19:ℕ)∣5:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  have h_11:¬(19:ℕ)∣11:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,or_self,not_false_eq_true]
theorem credit_p19_d9:v 19 (sig H_p19_d9)=1:=by
  rw [sig_p19_d9,show (11586960:ℕ)=19*609840 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<609840),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 609840=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d9:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d9*sig H_p19_d9:=by
  intro r hr hlt
  rw [sig_p19_d9,show H_p19_d9*11586960=2*2*2*2*2*2*2*3*3*3*3*3*3*5*5*7*7*11*11*11*11*19 by norm_num [H_p19_d9]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_19,or_self,not_false_eq_true]
theorem den_p19_d9:Den H_p19_d9=9:=den_of_exact pos_p19_d9 (by norm_num :0<304920) (by norm_num [H_p19_d9] : H_p19_d9=304920*9) (by rw [sig_p19_d9] : sig H_p19_d9=304920*38) (by decide)
theorem family_p19_d9 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:9∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d9) (by decide) hq hpq ha hb pos_p19_d9 cop_p19_d9 credit_p19_d9 smooth_p19_d9 (by rwa [den_p19_d9])
#print axioms family_p19_d9
def H_p19_d11:ℕ:=2^2*3^2*7^2*11*13
theorem sig_p19_d11:sig H_p19_d11=871416:=by
  unfold H_p19_d11
  rw [sigmul (show (2^2*3^2*7^2*11:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^2*3^2*7^2:ℕ).Coprime (11) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 2).pow_right 1)),
    sigmul (show (2^2*3^2:ℕ).Coprime (7^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 2)),
    sigmul (show (2^2:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 2).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p19_d11:0<H_p19_d11:=by norm_num [H_p19_d11]
theorem cop_p19_d11:H_p19_d11.Coprime 19:=by
  apply ((by decide : (19:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p19_d11=2*2*3*3*7*7*11*13 by norm_num [H_p19_d11]]
  have h_2:¬(19:ℕ)∣2:=by decide
  have h_3:¬(19:ℕ)∣3:=by decide
  have h_7:¬(19:ℕ)∣7:=by decide
  have h_11:¬(19:ℕ)∣11:=by decide
  have h_13:¬(19:ℕ)∣13:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (19:ℕ).Prime),h_2,h_3,h_7,h_11,h_13,or_self,not_false_eq_true]
theorem credit_p19_d11:v 19 (sig H_p19_d11)=1:=by
  rw [sig_p19_d11,show (871416:ℕ)=19*45864 by norm_num,v_mul (by norm_num :0<19) (by norm_num :0<45864),show v 19 19=1 from (by decide : (19:ℕ).Prime).factorization_self,show v 19 45864=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p19_d11:∀r:ℕ,r.Prime→19<r→¬r∣H_p19_d11*sig H_p19_d11:=by
  intro r hr hlt
  rw [sig_p19_d11,show H_p19_d11*871416=2*2*2*2*2*3*3*3*3*7*7*7*7*11*13*13*19 by norm_num [H_p19_d11]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_7,h_11,h_13,h_19,or_self,not_false_eq_true]
theorem den_p19_d11:Den H_p19_d11=11:=den_of_exact pos_p19_d11 (by norm_num :0<22932) (by norm_num [H_p19_d11] : H_p19_d11=22932*11) (by rw [sig_p19_d11] : sig H_p19_d11=22932*38) (by decide)
theorem family_p19_d11 {q a b:ℕ} (hq:q.Prime) (hpq:19<q) (ha:0<a) (hb:0<b) (hPay:11∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=19^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p19_d11) (by decide) hq hpq ha hb pos_p19_d11 cop_p19_d11 credit_p19_d11 smooth_p19_d11 (by rwa [den_p19_d11])
#print axioms family_p19_d11
def H_p31_d6:ℕ:=2^9*3^5*5*7^2*11*13*19
theorem sig_p31_d6:sig H_p31_d6=427900112640:=by
  unfold H_p31_d6
  rw [sigmul (show (2^9*3^5*5*7^2*11*13:ℕ).Coprime (19) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (11:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 1).pow_right 1)),
    sigmul (show (2^9*3^5*5*7^2*11:ℕ).Coprime (13) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^9*3^5*5*7^2:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 2).pow_right 1)),
    sigmul (show (2^9*3^5*5:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 9).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 5).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 2)),
    sigmul (show (2^9*3^5:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 5).pow_right 1)),
    sigmul (show (2^9:ℕ).Coprime (3^5) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 9).pow_right 5)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d6:0<H_p31_d6:=by norm_num [H_p31_d6]
theorem cop_p31_d6:H_p31_d6.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d6=2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*7*7*11*13*19 by norm_num [H_p31_d6]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_5:¬(31:ℕ)∣5:=by decide
  have h_7:¬(31:ℕ)∣7:=by decide
  have h_11:¬(31:ℕ)∣11:=by decide
  have h_13:¬(31:ℕ)∣13:=by decide
  have h_19:¬(31:ℕ)∣19:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_13,h_19,or_self,not_false_eq_true]
theorem credit_p31_d6:v 31 (sig H_p31_d6)=1:=by
  rw [sig_p31_d6,show (427900112640:ℕ)=31*13803229440 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<13803229440),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 13803229440=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d6:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d6*sig H_p31_d6:=by
  intro r hr hlt
  rw [sig_p31_d6,show H_p31_d6*427900112640=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*3*5*5*7*7*7*7*11*11*13*13*19*19*31 by norm_num [H_p31_d6]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_13,h_19,h_31,or_self,not_false_eq_true]
theorem den_p31_d6:Den H_p31_d6=6:=den_of_exact pos_p31_d6 (by norm_num :0<13803229440) (by norm_num [H_p31_d6] : H_p31_d6=13803229440*6) (by rw [sig_p31_d6] : sig H_p31_d6=13803229440*31) (by decide)
theorem family_p31_d6 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:6∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d6) (by decide) hq hpq ha hb pos_p31_d6 cop_p31_d6 credit_p31_d6 smooth_p31_d6 (by rwa [den_p31_d6])
#print axioms family_p31_d6
def H_p31_d7:ℕ:=2^9*3^3*5*7*11
theorem sig_p31_d7:sig H_p31_d7=23569920:=by
  unfold H_p31_d7
  rw [sigmul (show (2^9*3^3*5*7:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 1)),
    sigmul (show (2^9*3^3*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^9*3^3:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 1)),
    sigmul (show (2^9:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 9).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d7:0<H_p31_d7:=by norm_num [H_p31_d7]
theorem cop_p31_d7:H_p31_d7.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d7=2*2*2*2*2*2*2*2*2*3*3*3*5*7*11 by norm_num [H_p31_d7]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_5:¬(31:ℕ)∣5:=by decide
  have h_7:¬(31:ℕ)∣7:=by decide
  have h_11:¬(31:ℕ)∣11:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,or_self,not_false_eq_true]
theorem credit_p31_d7:v 31 (sig H_p31_d7)=1:=by
  rw [sig_p31_d7,show (23569920:ℕ)=31*760320 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<760320),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 760320=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d7:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d7*sig H_p31_d7:=by
  intro r hr hlt
  rw [sig_p31_d7,show H_p31_d7*23569920=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*5*5*7*11*11*31 by norm_num [H_p31_d7]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_31,or_self,not_false_eq_true]
theorem den_p31_d7:Den H_p31_d7=7:=den_of_exact pos_p31_d7 (by norm_num :0<760320) (by norm_num [H_p31_d7] : H_p31_d7=760320*7) (by rw [sig_p31_d7] : sig H_p31_d7=760320*31) (by decide)
theorem family_p31_d7 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:7∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d7) (by decide) hq hpq ha hb pos_p31_d7 cop_p31_d7 credit_p31_d7 smooth_p31_d7 (by rwa [den_p31_d7])
#print axioms family_p31_d7
def H_p31_d8:ℕ:=2^9*3^3*5*11
theorem sig_p31_d8:sig H_p31_d8=2946240:=by
  unfold H_p31_d8
  rw [sigmul (show (2^9*3^3*5:ℕ).Coprime (11) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 1).pow_right 1)),
    sigmul (show (2^9*3^3:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 9).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 1)),
    sigmul (show (2^9:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 9).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d8:0<H_p31_d8:=by norm_num [H_p31_d8]
theorem cop_p31_d8:H_p31_d8.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d8=2*2*2*2*2*2*2*2*2*3*3*3*5*11 by norm_num [H_p31_d8]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_5:¬(31:ℕ)∣5:=by decide
  have h_11:¬(31:ℕ)∣11:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_5,h_11,or_self,not_false_eq_true]
theorem credit_p31_d8:v 31 (sig H_p31_d8)=1:=by
  rw [sig_p31_d8,show (2946240:ℕ)=31*95040 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<95040),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 95040=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d8:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d8*sig H_p31_d8:=by
  intro r hr hlt
  rw [sig_p31_d8,show H_p31_d8*2946240=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*5*5*11*11*31 by norm_num [H_p31_d8]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_11,h_31,or_self,not_false_eq_true]
theorem den_p31_d8:Den H_p31_d8=8:=den_of_exact pos_p31_d8 (by norm_num :0<95040) (by norm_num [H_p31_d8] : H_p31_d8=95040*8) (by rw [sig_p31_d8] : sig H_p31_d8=95040*31) (by decide)
theorem family_p31_d8 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:8∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d8) (by decide) hq hpq ha hb pos_p31_d8 cop_p31_d8 credit_p31_d8 smooth_p31_d8 (by rwa [den_p31_d8])
#print axioms family_p31_d8
def H_p31_d9:ℕ:=2^4*3^3*5
theorem sig_p31_d9:sig H_p31_d9=7440:=by
  unfold H_p31_d9
  rw [sigmul (show (2^4*3^3:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 1)),
    sigmul (show (2^4:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 4).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d9:0<H_p31_d9:=by norm_num [H_p31_d9]
theorem cop_p31_d9:H_p31_d9.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d9=2*2*2*2*3*3*3*5 by norm_num [H_p31_d9]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_5:¬(31:ℕ)∣5:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_5,or_self,not_false_eq_true]
theorem credit_p31_d9:v 31 (sig H_p31_d9)=1:=by
  rw [sig_p31_d9,show (7440:ℕ)=31*240 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<240),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 240=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d9:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d9*sig H_p31_d9:=by
  intro r hr hlt
  rw [sig_p31_d9,show H_p31_d9*7440=2*2*2*2*2*2*2*2*3*3*3*3*5*5*31 by norm_num [H_p31_d9]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_31,or_self,not_false_eq_true]
theorem den_p31_d9:Den H_p31_d9=9:=den_of_exact pos_p31_d9 (by norm_num :0<240) (by norm_num [H_p31_d9] : H_p31_d9=240*9) (by rw [sig_p31_d9] : sig H_p31_d9=240*31) (by decide)
theorem family_p31_d9 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:9∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d9) (by decide) hq hpq ha hb pos_p31_d9 cop_p31_d9 credit_p31_d9 smooth_p31_d9 (by rwa [den_p31_d9])
#print axioms family_p31_d9
def H_p31_d10:ℕ:=2^4*3*5
theorem sig_p31_d10:sig H_p31_d10=744:=by
  unfold H_p31_d10
  rw [sigmul (show (2^4*3:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 1).pow_right 1)),
    sigmul (show (2^4:ℕ).Coprime (3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 4).pow_right 1)),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d10:0<H_p31_d10:=by norm_num [H_p31_d10]
theorem cop_p31_d10:H_p31_d10.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d10=2*2*2*2*3*5 by norm_num [H_p31_d10]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_5:¬(31:ℕ)∣5:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_5,or_self,not_false_eq_true]
theorem credit_p31_d10:v 31 (sig H_p31_d10)=1:=by
  rw [sig_p31_d10,show (744:ℕ)=31*24 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<24),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 24=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d10:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d10*sig H_p31_d10:=by
  intro r hr hlt
  rw [sig_p31_d10,show H_p31_d10*744=2*2*2*2*2*2*2*3*3*5*31 by norm_num [H_p31_d10]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_31,or_self,not_false_eq_true]
theorem den_p31_d10:Den H_p31_d10=10:=den_of_exact pos_p31_d10 (by norm_num :0<24) (by norm_num [H_p31_d10] : H_p31_d10=24*10) (by rw [sig_p31_d10] : sig H_p31_d10=24*31) (by decide)
theorem family_p31_d10 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:10∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d10) (by decide) hq hpq ha hb pos_p31_d10 cop_p31_d10 credit_p31_d10 smooth_p31_d10 (by rwa [den_p31_d10])
#print axioms family_p31_d10
def H_p31_d11:ℕ:=2^4*3*11
theorem sig_p31_d11:sig H_p31_d11=1488:=by
  unfold H_p31_d11
  rw [sigmul (show (2^4*3:ℕ).Coprime (11) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 1).pow_right 1)),
    sigmul (show (2^4:ℕ).Coprime (3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 4).pow_right 1)),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d11:0<H_p31_d11:=by norm_num [H_p31_d11]
theorem cop_p31_d11:H_p31_d11.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d11=2*2*2*2*3*11 by norm_num [H_p31_d11]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  have h_11:¬(31:ℕ)∣11:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,h_11,or_self,not_false_eq_true]
theorem credit_p31_d11:v 31 (sig H_p31_d11)=1:=by
  rw [sig_p31_d11,show (1488:ℕ)=31*48 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<48),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 48=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d11:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d11*sig H_p31_d11:=by
  intro r hr hlt
  rw [sig_p31_d11,show H_p31_d11*1488=2*2*2*2*2*2*2*2*3*3*11*31 by norm_num [H_p31_d11]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_11,h_31,or_self,not_false_eq_true]
theorem den_p31_d11:Den H_p31_d11=11:=den_of_exact pos_p31_d11 (by norm_num :0<48) (by norm_num [H_p31_d11] : H_p31_d11=48*11) (by rw [sig_p31_d11] : sig H_p31_d11=48*31) (by decide)
theorem family_p31_d11 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:11∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d11) (by decide) hq hpq ha hb pos_p31_d11 cop_p31_d11 credit_p31_d11 smooth_p31_d11 (by rwa [den_p31_d11])
#print axioms family_p31_d11
def H_p31_d12:ℕ:=2^4*3
theorem sig_p31_d12:sig H_p31_d12=124:=by
  unfold H_p31_d12
  rw [sigmul (show (2^4:ℕ).Coprime (3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 4).pow_right 1)),
    gpow (by decide : (2:ℕ).Prime),
    sigprime (by decide : (3:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p31_d12:0<H_p31_d12:=by norm_num [H_p31_d12]
theorem cop_p31_d12:H_p31_d12.Coprime 31:=by
  apply ((by decide : (31:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p31_d12=2*2*2*2*3 by norm_num [H_p31_d12]]
  have h_2:¬(31:ℕ)∣2:=by decide
  have h_3:¬(31:ℕ)∣3:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (31:ℕ).Prime),h_2,h_3,or_self,not_false_eq_true]
theorem credit_p31_d12:v 31 (sig H_p31_d12)=1:=by
  rw [sig_p31_d12,show (124:ℕ)=31*4 by norm_num,v_mul (by norm_num :0<31) (by norm_num :0<4),show v 31 31=1 from (by decide : (31:ℕ).Prime).factorization_self,show v 31 4=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p31_d12:∀r:ℕ,r.Prime→31<r→¬r∣H_p31_d12*sig H_p31_d12:=by
  intro r hr hlt
  rw [sig_p31_d12,show H_p31_d12*124=2*2*2*2*2*2*3*31 by norm_num [H_p31_d12]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_31,or_self,not_false_eq_true]
theorem den_p31_d12:Den H_p31_d12=12:=den_of_exact pos_p31_d12 (by norm_num :0<4) (by norm_num [H_p31_d12] : H_p31_d12=4*12) (by rw [sig_p31_d12] : sig H_p31_d12=4*31) (by decide)
theorem family_p31_d12 {q a b:ℕ} (hq:q.Prime) (hpq:31<q) (ha:0<a) (hb:0<b) (hPay:12∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=31^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p31_d12) (by decide) hq hpq ha hb pos_p31_d12 cop_p31_d12 credit_p31_d12 smooth_p31_d12 (by rwa [den_p31_d12])
#print axioms family_p31_d12
def H_p41_d8:ℕ:=2^19*3^3*5^3*7*11*13*31
theorem sig_p41_d8:sig H_p41_d8=281405988864000:=by
  unfold H_p41_d8
  rw [sigmul (show (2^19*3^3*5^3*7*11*13:ℕ).Coprime (31) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (2:ℕ)≠31)).pow_left 19).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (3:ℕ)≠31)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (5:ℕ)≠31)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (7:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (11:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (13:ℕ)≠31)).pow_left 1).pow_right 1)),
    sigmul (show (2^19*3^3*5^3*7*11:ℕ).Coprime (13) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 19).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^19*3^3*5^3*7:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 19).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 1)),
    sigmul (show (2^19*3^3*5^3:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 19).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 3).pow_right 1)),
    sigmul (show (2^19*3^3:ℕ).Coprime (5^3) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 19).pow_right 3)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 3)),
    sigmul (show (2^19:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 19).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p41_d8:0<H_p41_d8:=by norm_num [H_p41_d8]
theorem cop_p41_d8:H_p41_d8.Coprime 41:=by
  apply ((by decide : (41:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p41_d8=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*5*5*5*7*11*13*31 by norm_num [H_p41_d8]]
  have h_2:¬(41:ℕ)∣2:=by decide
  have h_3:¬(41:ℕ)∣3:=by decide
  have h_5:¬(41:ℕ)∣5:=by decide
  have h_7:¬(41:ℕ)∣7:=by decide
  have h_11:¬(41:ℕ)∣11:=by decide
  have h_13:¬(41:ℕ)∣13:=by decide
  have h_31:¬(41:ℕ)∣31:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (41:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_13,h_31,or_self,not_false_eq_true]
theorem credit_p41_d8:v 41 (sig H_p41_d8)=1:=by
  rw [sig_p41_d8,show (281405988864000:ℕ)=41*6863560704000 by norm_num,v_mul (by norm_num :0<41) (by norm_num :0<6863560704000),show v 41 41=1 from (by decide : (41:ℕ).Prime).factorization_self,show v 41 6863560704000=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem smooth_p41_d8:∀r:ℕ,r.Prime→41<r→¬r∣H_p41_d8*sig H_p41_d8:=by
  intro r hr hlt
  rw [sig_p41_d8,show H_p41_d8*281405988864000=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*5*5*5*5*5*5*7*7*11*11*13*13*31*31*41 by norm_num [H_p41_d8]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_41:¬r∣41:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_13,h_31,h_41,or_self,not_false_eq_true]
theorem den_p41_d8:Den H_p41_d8=8:=den_of_exact pos_p41_d8 (by norm_num :0<6863560704000) (by norm_num [H_p41_d8] : H_p41_d8=6863560704000*8) (by rw [sig_p41_d8] : sig H_p41_d8=6863560704000*41) (by decide)
theorem family_p41_d8 {q a b:ℕ} (hq:q.Prime) (hpq:41<q) (ha:0<a) (hb:0<b) (hPay:8∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=41^a*q^b:=by
  exact SmoothStockCoupon.smooth_family (H:=H_p41_d8) (by decide) hq hpq ha hb pos_p41_d8 cop_p41_d8 credit_p41_d8 smooth_p41_d8 (by rwa [den_p41_d8])
#print axioms family_p41_d8
end SmallSmoothCatalogue
