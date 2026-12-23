import SmallSmoothCatalogue
namespace RevisitExternalCouponCatalogue
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
theorem generic_avoid_family {H p q a b:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (ha:0<a) (hb:0<b) (hH:0<H) (hCP:H.Coprime p) (hP:v p (sig H)=1) (hN:¬q∣H*sig H) (hPay:Den H∣G q (b+1)):∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hCQ:H.Coprime q:=((hq.coprime_iff_not_dvd).mpr (fun h=>hN (dvd_mul_of_dvd_left h _))).symm
  have hQ:v q (sig H)=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>hN (dvd_mul_of_dvd_right h _))
  exact SmoothStockCoupon.family hp hq hpq ha hb hH hCP hCQ hP hQ hPay
def H_p13_d3:ℕ:=2^7*3^5*5*7*17
theorem sig_p13_d3:sig H_p13_d3=80196480:=by
  unfold H_p13_d3
  rw [sigmul (show (2^7*3^5*5*7:ℕ).Coprime (17) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (2:ℕ)≠17)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (3:ℕ)≠17)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (5:ℕ)≠17)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (7:ℕ)≠17)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^5*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^5:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 5).pow_right 1)),
    sigmul (show (2^7:ℕ).Coprime (3^5) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 7).pow_right 5)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p13_d3:0<H_p13_d3:=by norm_num [H_p13_d3]
theorem cop_p13_d3:H_p13_d3.Coprime 13:=by
  apply ((by decide : (13:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p13_d3=2*2*2*2*2*2*2*3*3*3*3*3*5*7*17 by norm_num [H_p13_d3]]
  have h_2:¬(13:ℕ)∣2:=by decide
  have h_3:¬(13:ℕ)∣3:=by decide
  have h_5:¬(13:ℕ)∣5:=by decide
  have h_7:¬(13:ℕ)∣7:=by decide
  have h_17:¬(13:ℕ)∣17:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (13:ℕ).Prime),h_2,h_3,h_5,h_7,h_17,or_self,not_false_eq_true]
theorem credit_p13_d3:v 13 (sig H_p13_d3)=1:=by
  rw [sig_p13_d3,show (80196480:ℕ)=13*6168960 by norm_num,v_mul (by norm_num :0<13) (by norm_num :0<6168960),show v 13 13=1 from (by decide : (13:ℕ).Prime).factorization_self,show v 13 6168960=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p13_d3 {r:ℕ} (hr:r.Prime) (hlt:13<r) (he_17:r≠17) :¬r∣H_p13_d3*sig H_p13_d3:=by
  rw [sig_p13_d3,show H_p13_d3*80196480=2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*3*5*5*7*7*13*17*17 by norm_num [H_p13_d3]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=fun hd=>he_17 ((Nat.prime_dvd_prime_iff_eq hr (by decide : (17:ℕ).Prime)).mp hd)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_17,or_self,not_false_eq_true]
theorem den_p13_d3:Den H_p13_d3=3:=SmallSmoothCatalogue.den_of_exact pos_p13_d3 (by norm_num :0<6168960) (by norm_num [H_p13_d3] : H_p13_d3=6168960*3) (by rw [sig_p13_d3] : sig H_p13_d3=6168960*13) (by decide)
theorem family_p13_d3 {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (he_17:q≠17) (ha:0<a) (hb:0<b) (hPay:3∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  exact generic_avoid_family (H:=H_p13_d3) (by decide) hq hpq ha hb pos_p13_d3 cop_p13_d3 credit_p13_d3 (avoid_p13_d3 hq hpq he_17 ) (by rwa [den_p13_d3])
#print axioms family_p13_d3
def H_p37_d8:ℕ:=2^8*3^2*5*7^2*13*19*73
theorem sig_p37_d8:sig H_p37_d8=47073892320:=by
  unfold H_p37_d8
  rw [sigmul (show (2^8*3^2*5*7^2*13*19:ℕ).Coprime (73) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (2:ℕ)≠73)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (3:ℕ)≠73)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (5:ℕ)≠73)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (7:ℕ)≠73)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (13:ℕ)≠73)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (19:ℕ)≠73)).pow_left 1).pow_right 1)),
    sigmul (show (2^8*3^2*5*7^2*13:ℕ).Coprime (19) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 1).pow_right 1)),
    sigmul (show (2^8*3^2*5*7^2:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)),
    sigmul (show (2^8*3^2*5:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 8).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 2)),
    sigmul (show (2^8*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^8:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 8).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime),
    sigprime (by decide : (73:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p37_d8:0<H_p37_d8:=by norm_num [H_p37_d8]
theorem cop_p37_d8:H_p37_d8.Coprime 37:=by
  apply ((by decide : (37:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p37_d8=2*2*2*2*2*2*2*2*3*3*5*7*7*13*19*73 by norm_num [H_p37_d8]]
  have h_2:¬(37:ℕ)∣2:=by decide
  have h_3:¬(37:ℕ)∣3:=by decide
  have h_5:¬(37:ℕ)∣5:=by decide
  have h_7:¬(37:ℕ)∣7:=by decide
  have h_13:¬(37:ℕ)∣13:=by decide
  have h_19:¬(37:ℕ)∣19:=by decide
  have h_73:¬(37:ℕ)∣73:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (37:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,h_19,h_73,or_self,not_false_eq_true]
theorem credit_p37_d8:v 37 (sig H_p37_d8)=1:=by
  rw [sig_p37_d8,show (47073892320:ℕ)=37*1272267360 by norm_num,v_mul (by norm_num :0<37) (by norm_num :0<1272267360),show v 37 37=1 from (by decide : (37:ℕ).Prime).factorization_self,show v 37 1272267360=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p37_d8 {r:ℕ} (hr:r.Prime) (hlt:37<r) (he_73:r≠73) :¬r∣H_p37_d8*sig H_p37_d8:=by
  rw [sig_p37_d8,show H_p37_d8*47073892320=2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*5*5*7*7*7*7*13*13*19*19*37*73*73 by norm_num [H_p37_d8]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_37:¬r∣37:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_73:¬r∣73:=fun hd=>he_73 ((Nat.prime_dvd_prime_iff_eq hr (by decide : (73:ℕ).Prime)).mp hd)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_19,h_37,h_73,or_self,not_false_eq_true]
theorem den_p37_d8:Den H_p37_d8=8:=SmallSmoothCatalogue.den_of_exact pos_p37_d8 (by norm_num :0<1272267360) (by norm_num [H_p37_d8] : H_p37_d8=1272267360*8) (by rw [sig_p37_d8] : sig H_p37_d8=1272267360*37) (by decide)
theorem family_p37_d8 {q a b:ℕ} (hq:q.Prime) (hpq:37<q) (he_73:q≠73) (ha:0<a) (hb:0<b) (hPay:8∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=37^a*q^b:=by
  exact generic_avoid_family (H:=H_p37_d8) (by decide) hq hpq ha hb pos_p37_d8 cop_p37_d8 credit_p37_d8 (avoid_p37_d8 hq hpq he_73 ) (by rwa [den_p37_d8])
#print axioms family_p37_d8
def H_p43_d8:ℕ:=2^15*3^4*5^2*7*11^2*17*19*31*257
theorem sig_p43_d8:sig H_p43_d8=777381463801958400:=by
  unfold H_p43_d8
  rw [sigmul (show (2^15*3^4*5^2*7*11^2*17*19*31:ℕ).Coprime (257) from (((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (2:ℕ)≠257)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (3:ℕ)≠257)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (5:ℕ)≠257)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (7:ℕ)≠257)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (11:ℕ)≠257)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (17:ℕ)≠257)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (19:ℕ)≠257)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (31:ℕ).Prime) (by decide : (257:ℕ).Prime)).mpr (by decide : (31:ℕ)≠257)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^4*5^2*7*11^2*17*19:ℕ).Coprime (31) from ((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (2:ℕ)≠31)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (3:ℕ)≠31)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (5:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (7:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (11:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (17:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (19:ℕ)≠31)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^4*5^2*7*11^2*17:ℕ).Coprime (19) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (11:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (17:ℕ)≠19)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^4*5^2*7*11^2:ℕ).Coprime (17) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (2:ℕ)≠17)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (3:ℕ)≠17)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (5:ℕ)≠17)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (7:ℕ)≠17)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (11:ℕ)≠17)).pow_left 2).pow_right 1)),
    sigmul (show (2^15*3^4*5^2*7:ℕ).Coprime (11^2) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 15).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 4).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 1).pow_right 2)),
    sigmul (show (2^15*3^4*5^2:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 4).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 2).pow_right 1)),
    sigmul (show (2^15*3^4:ℕ).Coprime (5^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 15).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 4).pow_right 2)),
    sigmul (show (2^15:ℕ).Coprime (3^4) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 15).pow_right 4)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    gpow (by decide : (11:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (257:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p43_d8:0<H_p43_d8:=by norm_num [H_p43_d8]
theorem cop_p43_d8:H_p43_d8.Coprime 43:=by
  apply ((by decide : (43:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p43_d8=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*5*5*7*11*11*17*19*31*257 by norm_num [H_p43_d8]]
  have h_2:¬(43:ℕ)∣2:=by decide
  have h_3:¬(43:ℕ)∣3:=by decide
  have h_5:¬(43:ℕ)∣5:=by decide
  have h_7:¬(43:ℕ)∣7:=by decide
  have h_11:¬(43:ℕ)∣11:=by decide
  have h_17:¬(43:ℕ)∣17:=by decide
  have h_19:¬(43:ℕ)∣19:=by decide
  have h_31:¬(43:ℕ)∣31:=by decide
  have h_257:¬(43:ℕ)∣257:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (43:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_17,h_19,h_31,h_257,or_self,not_false_eq_true]
theorem credit_p43_d8:v 43 (sig H_p43_d8)=1:=by
  rw [sig_p43_d8,show (777381463801958400:ℕ)=43*18078638693068800 by norm_num,v_mul (by norm_num :0<43) (by norm_num :0<18078638693068800),show v 43 43=1 from (by decide : (43:ℕ).Prime).factorization_self,show v 43 18078638693068800=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p43_d8 {r:ℕ} (hr:r.Prime) (hlt:43<r) (he_257:r≠257) :¬r∣H_p43_d8*sig H_p43_d8:=by
  rw [sig_p43_d8,show H_p43_d8*777381463801958400=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*5*5*5*5*7*7*11*11*11*11*17*17*19*19*31*31*43*257*257 by norm_num [H_p43_d8]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_43:¬r∣43:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_257:¬r∣257:=fun hd=>he_257 ((Nat.prime_dvd_prime_iff_eq hr (by decide : (257:ℕ).Prime)).mp hd)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_17,h_19,h_31,h_43,h_257,or_self,not_false_eq_true]
theorem den_p43_d8:Den H_p43_d8=8:=SmallSmoothCatalogue.den_of_exact pos_p43_d8 (by norm_num :0<18078638693068800) (by norm_num [H_p43_d8] : H_p43_d8=18078638693068800*8) (by rw [sig_p43_d8] : sig H_p43_d8=18078638693068800*43) (by decide)
theorem family_p43_d8 {q a b:ℕ} (hq:q.Prime) (hpq:43<q) (he_257:q≠257) (ha:0<a) (hb:0<b) (hPay:8∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=43^a*q^b:=by
  exact generic_avoid_family (H:=H_p43_d8) (by decide) hq hpq ha hb pos_p43_d8 cop_p43_d8 credit_p43_d8 (avoid_p43_d8 hq hpq he_257 ) (by rwa [den_p43_d8])
#print axioms family_p43_d8
def H_p43_d10:ℕ:=2^13*3^2*5*7*13*127
theorem sig_p43_d10:sig H_p43_d10=18319601664:=by
  unfold H_p43_d10
  rw [sigmul (show (2^13*3^2*5*7*13:ℕ).Coprime (127) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (127:ℕ).Prime)).mpr (by decide : (2:ℕ)≠127)).pow_left 13).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (127:ℕ).Prime)).mpr (by decide : (3:ℕ)≠127)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (127:ℕ).Prime)).mpr (by decide : (5:ℕ)≠127)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (127:ℕ).Prime)).mpr (by decide : (7:ℕ)≠127)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (127:ℕ).Prime)).mpr (by decide : (13:ℕ)≠127)).pow_left 1).pow_right 1)),
    sigmul (show (2^13*3^2*5*7:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 13).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^13*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 13).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^13*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 13).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^13:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 13).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (127:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p43_d10:0<H_p43_d10:=by norm_num [H_p43_d10]
theorem cop_p43_d10:H_p43_d10.Coprime 43:=by
  apply ((by decide : (43:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p43_d10=2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*5*7*13*127 by norm_num [H_p43_d10]]
  have h_2:¬(43:ℕ)∣2:=by decide
  have h_3:¬(43:ℕ)∣3:=by decide
  have h_5:¬(43:ℕ)∣5:=by decide
  have h_7:¬(43:ℕ)∣7:=by decide
  have h_13:¬(43:ℕ)∣13:=by decide
  have h_127:¬(43:ℕ)∣127:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (43:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,h_127,or_self,not_false_eq_true]
theorem credit_p43_d10:v 43 (sig H_p43_d10)=1:=by
  rw [sig_p43_d10,show (18319601664:ℕ)=43*426037248 by norm_num,v_mul (by norm_num :0<43) (by norm_num :0<426037248),show v 43 43=1 from (by decide : (43:ℕ).Prime).factorization_self,show v 43 426037248=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p43_d10 {r:ℕ} (hr:r.Prime) (hlt:43<r) (he_127:r≠127) :¬r∣H_p43_d10*sig H_p43_d10:=by
  rw [sig_p43_d10,show H_p43_d10*18319601664=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*5*7*7*13*13*43*127*127 by norm_num [H_p43_d10]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_43:¬r∣43:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_127:¬r∣127:=fun hd=>he_127 ((Nat.prime_dvd_prime_iff_eq hr (by decide : (127:ℕ).Prime)).mp hd)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_43,h_127,or_self,not_false_eq_true]
theorem den_p43_d10:Den H_p43_d10=10:=SmallSmoothCatalogue.den_of_exact pos_p43_d10 (by norm_num :0<426037248) (by norm_num [H_p43_d10] : H_p43_d10=426037248*10) (by rw [sig_p43_d10] : sig H_p43_d10=426037248*43) (by decide)
theorem family_p43_d10 {q a b:ℕ} (hq:q.Prime) (hpq:43<q) (he_127:q≠127) (ha:0<a) (hb:0<b) (hPay:10∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=43^a*q^b:=by
  exact generic_avoid_family (H:=H_p43_d10) (by decide) hq hpq ha hb pos_p43_d10 cop_p43_d10 credit_p43_d10 (avoid_p43_d10 hq hpq he_127 ) (by rwa [den_p43_d10])
#print axioms family_p43_d10
def H_p61_d11:ℕ:=2^11*3^5*5^2*7^2*11*13^2*19*31
theorem sig_p61_d11:sig H_p61_d11=3701724974438400:=by
  unfold H_p61_d11
  rw [sigmul (show (2^11*3^5*5^2*7^2*11*13^2*19:ℕ).Coprime (31) from ((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (2:ℕ)≠31)).pow_left 11).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (3:ℕ)≠31)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (5:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (7:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (11:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (13:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (19:ℕ)≠31)).pow_left 1).pow_right 1)),
    sigmul (show (2^11*3^5*5^2*7^2*11*13^2:ℕ).Coprime (19) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 11).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (11:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 2).pow_right 1)),
    sigmul (show (2^11*3^5*5^2*7^2*11:ℕ).Coprime (13^2) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 11).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 5).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 2)),
    sigmul (show (2^11*3^5*5^2*7^2:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 11).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 2).pow_right 1)),
    sigmul (show (2^11*3^5*5^2:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 11).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 5).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 2).pow_right 2)),
    sigmul (show (2^11*3^5:ℕ).Coprime (5^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 11).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 5).pow_right 2)),
    sigmul (show (2^11:ℕ).Coprime (3^5) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 11).pow_right 5)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    gpow (by decide : (13:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p61_d11:0<H_p61_d11:=by norm_num [H_p61_d11]
theorem cop_p61_d11:H_p61_d11.Coprime 61:=by
  apply ((by decide : (61:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p61_d11=2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*5*7*7*11*13*13*19*31 by norm_num [H_p61_d11]]
  have h_2:¬(61:ℕ)∣2:=by decide
  have h_3:¬(61:ℕ)∣3:=by decide
  have h_5:¬(61:ℕ)∣5:=by decide
  have h_7:¬(61:ℕ)∣7:=by decide
  have h_11:¬(61:ℕ)∣11:=by decide
  have h_13:¬(61:ℕ)∣13:=by decide
  have h_19:¬(61:ℕ)∣19:=by decide
  have h_31:¬(61:ℕ)∣31:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (61:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_13,h_19,h_31,or_self,not_false_eq_true]
theorem credit_p61_d11:v 61 (sig H_p61_d11)=1:=by
  rw [sig_p61_d11,show (3701724974438400:ℕ)=61*60684015974400 by norm_num,v_mul (by norm_num :0<61) (by norm_num :0<60684015974400),show v 61 61=1 from (by decide : (61:ℕ).Prime).factorization_self,show v 61 60684015974400=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p61_d11 {r:ℕ} (hr:r.Prime) (hlt:61<r) :¬r∣H_p61_d11*sig H_p61_d11:=by
  rw [sig_p61_d11,show H_p61_d11*3701724974438400=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*3*3*5*5*5*5*7*7*7*7*11*13*13*13*13*19*19*31*31*61 by norm_num [H_p61_d11]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_61:¬r∣61:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_13,h_19,h_31,h_61,or_self,not_false_eq_true]
theorem den_p61_d11:Den H_p61_d11=11:=SmallSmoothCatalogue.den_of_exact pos_p61_d11 (by norm_num :0<60684015974400) (by norm_num [H_p61_d11] : H_p61_d11=60684015974400*11) (by rw [sig_p61_d11] : sig H_p61_d11=60684015974400*61) (by decide)
theorem family_p61_d11 {q a b:ℕ} (hq:q.Prime) (hpq:61<q) (ha:0<a) (hb:0<b) (hPay:11∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=61^a*q^b:=by
  exact generic_avoid_family (H:=H_p61_d11) (by decide) hq hpq ha hb pos_p61_d11 cop_p61_d11 credit_p61_d11 (avoid_p61_d11 hq hpq ) (by rwa [den_p61_d11])
#print axioms family_p61_d11
def H_p73_d15:ℕ:=2^8*3^3*5^3*7^2*13*19
theorem sig_p73_d15:sig H_p73_d15=50890694400:=by
  unfold H_p73_d15
  rw [sigmul (show (2^8*3^3*5^3*7^2*13:ℕ).Coprime (19) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 1).pow_right 1)),
    sigmul (show (2^8*3^3*5^3*7^2:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)),
    sigmul (show (2^8*3^3*5^3:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 8).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 3).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 3).pow_right 2)),
    sigmul (show (2^8*3^3:ℕ).Coprime (5^3) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 8).pow_right 3)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 3)),
    sigmul (show (2^8:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 8).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p73_d15:0<H_p73_d15:=by norm_num [H_p73_d15]
theorem cop_p73_d15:H_p73_d15.Coprime 73:=by
  apply ((by decide : (73:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p73_d15=2*2*2*2*2*2*2*2*3*3*3*5*5*5*7*7*13*19 by norm_num [H_p73_d15]]
  have h_2:¬(73:ℕ)∣2:=by decide
  have h_3:¬(73:ℕ)∣3:=by decide
  have h_5:¬(73:ℕ)∣5:=by decide
  have h_7:¬(73:ℕ)∣7:=by decide
  have h_13:¬(73:ℕ)∣13:=by decide
  have h_19:¬(73:ℕ)∣19:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (73:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,h_19,or_self,not_false_eq_true]
theorem credit_p73_d15:v 73 (sig H_p73_d15)=1:=by
  rw [sig_p73_d15,show (50890694400:ℕ)=73*697132800 by norm_num,v_mul (by norm_num :0<73) (by norm_num :0<697132800),show v 73 73=1 from (by decide : (73:ℕ).Prime).factorization_self,show v 73 697132800=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p73_d15 {r:ℕ} (hr:r.Prime) (hlt:73<r) :¬r∣H_p73_d15*sig H_p73_d15:=by
  rw [sig_p73_d15,show H_p73_d15*50890694400=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*5*5*5*5*7*7*7*7*13*13*19*19*73 by norm_num [H_p73_d15]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_73:¬r∣73:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_19,h_73,or_self,not_false_eq_true]
theorem den_p73_d15:Den H_p73_d15=15:=SmallSmoothCatalogue.den_of_exact pos_p73_d15 (by norm_num :0<697132800) (by norm_num [H_p73_d15] : H_p73_d15=697132800*15) (by rw [sig_p73_d15] : sig H_p73_d15=697132800*73) (by decide)
theorem family_p73_d15 {q a b:ℕ} (hq:q.Prime) (hpq:73<q) (ha:0<a) (hb:0<b) (hPay:15∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=73^a*q^b:=by
  exact generic_avoid_family (H:=H_p73_d15) (by decide) hq hpq ha hb pos_p73_d15 cop_p73_d15 credit_p73_d15 (avoid_p73_d15 hq hpq ) (by rwa [den_p73_d15])
#print axioms family_p73_d15
def H_p127_d25:ℕ:=2^8*3^3*5^3*7^2*13*19^2*37*73
theorem sig_p127_d25:sig H_p127_d25=2726143252035840:=by
  unfold H_p127_d25
  rw [sigmul (show (2^8*3^3*5^3*7^2*13*19^2*37:ℕ).Coprime (73) from ((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (2:ℕ)≠73)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (3:ℕ)≠73)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (5:ℕ)≠73)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (7:ℕ)≠73)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (13:ℕ)≠73)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (19:ℕ)≠73)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (37:ℕ).Prime) (by decide : (73:ℕ).Prime)).mpr (by decide : (37:ℕ)≠73)).pow_left 1).pow_right 1)),
    sigmul (show (2^8*3^3*5^3*7^2*13*19^2:ℕ).Coprime (37) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (2:ℕ)≠37)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (3:ℕ)≠37)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (5:ℕ)≠37)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (7:ℕ)≠37)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (13:ℕ)≠37)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (37:ℕ).Prime)).mpr (by decide : (19:ℕ)≠37)).pow_left 2).pow_right 1)),
    sigmul (show (2^8*3^3*5^3*7^2*13:ℕ).Coprime (19^2) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 8).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 3).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 3).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 1).pow_right 2)),
    sigmul (show (2^8*3^3*5^3*7^2:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 8).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 3).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)),
    sigmul (show (2^8*3^3*5^3:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 8).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 3).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 3).pow_right 2)),
    sigmul (show (2^8*3^3:ℕ).Coprime (5^3) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 8).pow_right 3)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 3).pow_right 3)),
    sigmul (show (2^8:ℕ).Coprime (3^3) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 8).pow_right 3)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    gpow (by decide : (19:ℕ).Prime),
    sigprime (by decide : (37:ℕ).Prime),
    sigprime (by decide : (73:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p127_d25:0<H_p127_d25:=by norm_num [H_p127_d25]
theorem cop_p127_d25:H_p127_d25.Coprime 127:=by
  apply ((by decide : (127:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p127_d25=2*2*2*2*2*2*2*2*3*3*3*5*5*5*7*7*13*19*19*37*73 by norm_num [H_p127_d25]]
  have h_2:¬(127:ℕ)∣2:=by decide
  have h_3:¬(127:ℕ)∣3:=by decide
  have h_5:¬(127:ℕ)∣5:=by decide
  have h_7:¬(127:ℕ)∣7:=by decide
  have h_13:¬(127:ℕ)∣13:=by decide
  have h_19:¬(127:ℕ)∣19:=by decide
  have h_37:¬(127:ℕ)∣37:=by decide
  have h_73:¬(127:ℕ)∣73:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (127:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,h_19,h_37,h_73,or_self,not_false_eq_true]
theorem credit_p127_d25:v 127 (sig H_p127_d25)=1:=by
  rw [sig_p127_d25,show (2726143252035840:ℕ)=127*21465694897920 by norm_num,v_mul (by norm_num :0<127) (by norm_num :0<21465694897920),show v 127 127=1 from (by decide : (127:ℕ).Prime).factorization_self,show v 127 21465694897920=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p127_d25 {r:ℕ} (hr:r.Prime) (hlt:127<r) :¬r∣H_p127_d25*sig H_p127_d25:=by
  rw [sig_p127_d25,show H_p127_d25*2726143252035840=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*5*5*5*5*7*7*7*7*13*13*19*19*19*19*37*37*73*73*127 by norm_num [H_p127_d25]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_37:¬r∣37:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_73:¬r∣73:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_127:¬r∣127:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_19,h_37,h_73,h_127,or_self,not_false_eq_true]
theorem den_p127_d25:Den H_p127_d25=25:=SmallSmoothCatalogue.den_of_exact pos_p127_d25 (by norm_num :0<21465694897920) (by norm_num [H_p127_d25] : H_p127_d25=21465694897920*25) (by rw [sig_p127_d25] : sig H_p127_d25=21465694897920*127) (by decide)
theorem family_p127_d25 {q a b:ℕ} (hq:q.Prime) (hpq:127<q) (ha:0<a) (hb:0<b) (hPay:25∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=127^a*q^b:=by
  exact generic_avoid_family (H:=H_p127_d25) (by decide) hq hpq ha hb pos_p127_d25 cop_p127_d25 credit_p127_d25 (avoid_p127_d25 hq hpq ) (by rwa [den_p127_d25])
#print axioms family_p127_d25
def H_p257_d43:ℕ:=2^15*3^5*5^2*7^2*11*13*17*19*31*43
theorem sig_p257_d43:sig H_p257_d43=3589431536878387200:=by
  unfold H_p257_d43
  rw [sigmul (show (2^15*3^5*5^2*7^2*11*13*17*19*31:ℕ).Coprime (43) from ((((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (2:ℕ)≠43)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (3:ℕ)≠43)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (5:ℕ)≠43)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (7:ℕ)≠43)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (11:ℕ)≠43)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (13:ℕ)≠43)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (17:ℕ)≠43)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (19:ℕ)≠43)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (31:ℕ).Prime) (by decide : (43:ℕ).Prime)).mpr (by decide : (31:ℕ)≠43)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^5*5^2*7^2*11*13*17*19:ℕ).Coprime (31) from (((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (2:ℕ)≠31)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (3:ℕ)≠31)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (5:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (7:ℕ)≠31)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (11:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (13:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (17:ℕ)≠31)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (19:ℕ).Prime) (by decide : (31:ℕ).Prime)).mpr (by decide : (19:ℕ)≠31)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^5*5^2*7^2*11*13*17:ℕ).Coprime (19) from ((((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (2:ℕ)≠19)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (3:ℕ)≠19)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (5:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (7:ℕ)≠19)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (11:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (13:ℕ)≠19)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (19:ℕ).Prime)).mpr (by decide : (17:ℕ)≠19)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^5*5^2*7^2*11*13:ℕ).Coprime (17) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (2:ℕ)≠17)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (3:ℕ)≠17)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (5:ℕ)≠17)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (7:ℕ)≠17)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (11:ℕ)≠17)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (13:ℕ)≠17)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^5*5^2*7^2*11:ℕ).Coprime (13) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (11:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (11:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^15*3^5*5^2*7^2:ℕ).Coprime (11) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (2:ℕ)≠11)).pow_left 15).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (3:ℕ)≠11)).pow_left 5).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (5:ℕ)≠11)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (11:ℕ).Prime)).mpr (by decide : (7:ℕ)≠11)).pow_left 2).pow_right 1)),
    sigmul (show (2^15*3^5*5^2:ℕ).Coprime (7^2) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 15).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 5).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 2).pow_right 2)),
    sigmul (show (2^15*3^5:ℕ).Coprime (5^2) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 15).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 5).pow_right 2)),
    sigmul (show (2^15:ℕ).Coprime (3^5) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 15).pow_right 5)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    gpow (by decide : (5:ℕ).Prime),
    gpow (by decide : (7:ℕ).Prime),
    sigprime (by decide : (11:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    sigprime (by decide : (17:ℕ).Prime),
    sigprime (by decide : (19:ℕ).Prime),
    sigprime (by decide : (31:ℕ).Prime),
    sigprime (by decide : (43:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p257_d43:0<H_p257_d43:=by norm_num [H_p257_d43]
theorem cop_p257_d43:H_p257_d43.Coprime 257:=by
  apply ((by decide : (257:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p257_d43=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*5*5*7*7*11*13*17*19*31*43 by norm_num [H_p257_d43]]
  have h_2:¬(257:ℕ)∣2:=by decide
  have h_3:¬(257:ℕ)∣3:=by decide
  have h_5:¬(257:ℕ)∣5:=by decide
  have h_7:¬(257:ℕ)∣7:=by decide
  have h_11:¬(257:ℕ)∣11:=by decide
  have h_13:¬(257:ℕ)∣13:=by decide
  have h_17:¬(257:ℕ)∣17:=by decide
  have h_19:¬(257:ℕ)∣19:=by decide
  have h_31:¬(257:ℕ)∣31:=by decide
  have h_43:¬(257:ℕ)∣43:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (257:ℕ).Prime),h_2,h_3,h_5,h_7,h_11,h_13,h_17,h_19,h_31,h_43,or_self,not_false_eq_true]
theorem credit_p257_d43:v 257 (sig H_p257_d43)=1:=by
  rw [sig_p257_d43,show (3589431536878387200:ℕ)=257*13966659676569600 by norm_num,v_mul (by norm_num :0<257) (by norm_num :0<13966659676569600),show v 257 257=1 from (by decide : (257:ℕ).Prime).factorization_self,show v 257 13966659676569600=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p257_d43 {r:ℕ} (hr:r.Prime) (hlt:257<r) :¬r∣H_p257_d43*sig H_p257_d43:=by
  rw [sig_p257_d43,show H_p257_d43*3589431536878387200=2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*3*3*3*3*3*3*5*5*5*5*7*7*7*7*11*11*13*13*17*17*19*19*31*31*43*257 by norm_num [H_p257_d43]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_11:¬r∣11:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_19:¬r∣19:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_31:¬r∣31:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_43:¬r∣43:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_257:¬r∣257:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_11,h_13,h_17,h_19,h_31,h_43,h_257,or_self,not_false_eq_true]
theorem den_p257_d43:Den H_p257_d43=43:=SmallSmoothCatalogue.den_of_exact pos_p257_d43 (by norm_num :0<13966659676569600) (by norm_num [H_p257_d43] : H_p257_d43=13966659676569600*43) (by rw [sig_p257_d43] : sig H_p257_d43=13966659676569600*257) (by decide)
theorem family_p257_d43 {q a b:ℕ} (hq:q.Prime) (hpq:257<q) (ha:0<a) (hb:0<b) (hPay:43∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=257^a*q^b:=by
  exact generic_avoid_family (H:=H_p257_d43) (by decide) hq hpq ha hb pos_p257_d43 cop_p257_d43 credit_p257_d43 (avoid_p257_d43 hq hpq ) (by rwa [den_p257_d43])
#print axioms family_p257_d43
def H_p307_d67:ℕ:=2^7*3^2*5*7*13*17^2*67
theorem sig_p307_d67:sig H_p307_d67=46505047680:=by
  unfold H_p307_d67
  rw [sigmul (show (2^7*3^2*5*7*13*17^2:ℕ).Coprime (67) from (((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (2:ℕ)≠67)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (3:ℕ)≠67)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (5:ℕ)≠67)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (7:ℕ)≠67)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (13:ℕ)≠67)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (17:ℕ).Prime) (by decide : (67:ℕ).Prime)).mpr (by decide : (17:ℕ)≠67)).pow_left 2).pow_right 1)),
    sigmul (show (2^7*3^2*5*7*13:ℕ).Coprime (17^2) from ((((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (2:ℕ)≠17)).pow_left 7).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (3:ℕ)≠17)).pow_left 2).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (5:ℕ)≠17)).pow_left 1).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (7:ℕ)≠17)).pow_left 1).pow_right 2)).mul_left ((((Nat.coprime_primes (by decide : (13:ℕ).Prime) (by decide : (17:ℕ).Prime)).mpr (by decide : (13:ℕ)≠17)).pow_left 1).pow_right 2)),
    sigmul (show (2^7*3^2*5*7:ℕ).Coprime (13) from (((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (2:ℕ)≠13)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (3:ℕ)≠13)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (5:ℕ)≠13)).pow_left 1).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (7:ℕ).Prime) (by decide : (13:ℕ).Prime)).mpr (by decide : (7:ℕ)≠13)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2*5:ℕ).Coprime (7) from ((((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (2:ℕ)≠7)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (3:ℕ)≠7)).pow_left 2).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (5:ℕ).Prime) (by decide : (7:ℕ).Prime)).mpr (by decide : (5:ℕ)≠7)).pow_left 1).pow_right 1)),
    sigmul (show (2^7*3^2:ℕ).Coprime (5) from (((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (2:ℕ)≠5)).pow_left 7).pow_right 1)).mul_left ((((Nat.coprime_primes (by decide : (3:ℕ).Prime) (by decide : (5:ℕ).Prime)).mpr (by decide : (3:ℕ)≠5)).pow_left 2).pow_right 1)),
    sigmul (show (2^7:ℕ).Coprime (3^2) from ((((Nat.coprime_primes (by decide : (2:ℕ).Prime) (by decide : (3:ℕ).Prime)).mpr (by decide : (2:ℕ)≠3)).pow_left 7).pow_right 2)),
    gpow (by decide : (2:ℕ).Prime),
    gpow (by decide : (3:ℕ).Prime),
    sigprime (by decide : (5:ℕ).Prime),
    sigprime (by decide : (7:ℕ).Prime),
    sigprime (by decide : (13:ℕ).Prime),
    gpow (by decide : (17:ℕ).Prime),
    sigprime (by decide : (67:ℕ).Prime)]
  norm_num [G,Finset.sum_range_succ]
theorem pos_p307_d67:0<H_p307_d67:=by norm_num [H_p307_d67]
theorem cop_p307_d67:H_p307_d67.Coprime 307:=by
  apply ((by decide : (307:ℕ).Prime).coprime_iff_not_dvd.mpr ?_).symm
  rw [show H_p307_d67=2*2*2*2*2*2*2*3*3*5*7*13*17*17*67 by norm_num [H_p307_d67]]
  have h_2:¬(307:ℕ)∣2:=by decide
  have h_3:¬(307:ℕ)∣3:=by decide
  have h_5:¬(307:ℕ)∣5:=by decide
  have h_7:¬(307:ℕ)∣7:=by decide
  have h_13:¬(307:ℕ)∣13:=by decide
  have h_17:¬(307:ℕ)∣17:=by decide
  have h_67:¬(307:ℕ)∣67:=by decide
  simp only [Nat.Prime.dvd_mul (by decide : (307:ℕ).Prime),h_2,h_3,h_5,h_7,h_13,h_17,h_67,or_self,not_false_eq_true]
theorem credit_p307_d67:v 307 (sig H_p307_d67)=1:=by
  rw [sig_p307_d67,show (46505047680:ℕ)=307*151482240 by norm_num,v_mul (by norm_num :0<307) (by norm_num :0<151482240),show v 307 307=1 from (by decide : (307:ℕ).Prime).factorization_self,show v 307 151482240=0 from Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
theorem avoid_p307_d67 {r:ℕ} (hr:r.Prime) (hlt:307<r) :¬r∣H_p307_d67*sig H_p307_d67:=by
  rw [sig_p307_d67,show H_p307_d67*46505047680=2*2*2*2*2*2*2*2*2*2*2*2*2*2*3*3*3*3*5*5*7*7*13*13*17*17*17*17*67*307 by norm_num [H_p307_d67]]
  have h_2:¬r∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_3:¬r∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_5:¬r∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_7:¬r∣7:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_13:¬r∣13:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_17:¬r∣17:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_67:¬r∣67:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h_307:¬r∣307:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simp only [Nat.Prime.dvd_mul hr,h_2,h_3,h_5,h_7,h_13,h_17,h_67,h_307,or_self,not_false_eq_true]
theorem den_p307_d67:Den H_p307_d67=67:=SmallSmoothCatalogue.den_of_exact pos_p307_d67 (by norm_num :0<151482240) (by norm_num [H_p307_d67] : H_p307_d67=151482240*67) (by rw [sig_p307_d67] : sig H_p307_d67=151482240*307) (by decide)
theorem family_p307_d67 {q a b:ℕ} (hq:q.Prime) (hpq:307<q) (ha:0<a) (hb:0<b) (hPay:67∣G q (b+1)):
    ∃m:ℕ,0<m∧Den m=307^a*q^b:=by
  exact generic_avoid_family (H:=H_p307_d67) (by decide) hq hpq ha hb pos_p307_d67 cop_p307_d67 credit_p307_d67 (avoid_p307_d67 hq hpq ) (by rwa [den_p307_d67])
#print axioms family_p307_d67
end RevisitExternalCouponCatalogue
