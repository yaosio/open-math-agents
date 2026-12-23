import AtomicRankTwoSearch
import FuelModPower
namespace FourCycle17101
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
theorem pr_2:(2:ℕ).Prime:=by decide
theorem pr_3:(3:ℕ).Prime:=by decide
theorem pr_5:(5:ℕ).Prime:=by decide
theorem pr_11:(11:ℕ).Prime:=by decide
theorem pr_13:(13:ℕ).Prime:=by decide
theorem pr_17:(17:ℕ).Prime:=by decide
theorem pr_29:(29:ℕ).Prime:=by decide
theorem pr_71:(71:ℕ).Prime:=by decide
theorem pr_101:(101:ℕ).Prime:=by decide
theorem pr_251:(251:ℕ).Prime:=by decide
theorem pr_433:(433:ℕ).Prime:=by decide
theorem pr_88741:(88741:ℕ).Prime:=by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=18) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^2)*(5^1)*(17^1)*(29^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((h|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=17:=(Nat.prime_dvd_prime_iff_eq hq pr_17).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=29:=(Nat.prime_dvd_prime_iff_eq hq pr_29).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_2825759:(2825759:ℕ).Prime:=by
  apply FuelModPower.prime_from_fuel_order (g:=31) (f:=23) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(13^1)*(251^1)*(433^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=13:=(Nat.prime_dvd_prime_iff_eq hq pr_13).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=251:=(Nat.prime_dvd_prime_iff_eq hq pr_251).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=433:=(Nat.prime_dvd_prime_iff_eq hq pr_433).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_5651519:(5651519:ℕ).Prime:=by
  apply FuelModPower.prime_from_fuel_order (g:=11) (f:=24) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(2825759^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=2825759:=(Nat.prime_dvd_prime_iff_eq hq pr_2825759).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_2141993519227:(2141993519227:ℕ).Prime:=by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=42) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^2)*(11^1)*(17^1)*(71^1)*(101^1)*(88741^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=11:=(Nat.prime_dvd_prime_iff_eq hq pr_11).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=17:=(Nat.prime_dvd_prime_iff_eq hq pr_17).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=71:=(Nat.prime_dvd_prime_iff_eq hq pr_71).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=101:=(Nat.prime_dvd_prime_iff_eq hq pr_101).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=88741:=(Nat.prime_dvd_prime_iff_eq hq pr_88741).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
def H:ℕ:=2141993519227*5651519*2^7
theorem h_sig:sig H=3086907399515793772800:=by
  unfold H;rw [sigmul (by decide : (2141993519227*5651519:ℕ).Coprime (2^7)),sigmul (by decide : (2141993519227:ℕ).Coprime 5651519),sigprime pr_2141993519227,sigprime pr_5651519,gpow Nat.prime_two]
  decide
theorem hPay:Den H∣G 17 11 := by
  have hG:G 17 11=2141993519227:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1)
    exact (G_sub_one 17 11 (by decide)).trans (by norm_num)
  exact (ResidualPoweredCoupon.paid_iff (by decide :0<H) (Gpos _ _ (by decide))).mpr (by rw [hG,h_sig];decide)
theorem hP:v 17 (sig H)=1:=by rw [h_sig,show (3086907399515793772800:ℕ)=17*181582788206811398400 by decide,v_mul (by decide :0<17) (by decide :0<181582788206811398400),show v 17 17=1 from pr_17.factorization_self,show v 17 181582788206811398400=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
theorem hQ:v 101 (sig H)=0:=by rw [h_sig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬101∣3086907399515793772800)

/-- A funded descendant cycle yields an infinite family, with exact
source-length periodicity rather than merely one huge witness. -/
theorem family (a b:ℕ) (ha:0<a) (hb:0<b)
    (hL:11∣a+v 17 (G 101 (b+1))+2)
    (hQuiet:¬101∣G 17 (a+v 17 (G 101 (b+1))+2)):
    Den (17^(a+v 17 (G 101 (b+1))+1)*101^b*H)=17^a*101^b := by
  have hV:v 101 (G 17 (a+v 17 (G 101 (b+1))+2))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  have hFund:G 17 11∣G 17 (a+v 17 (G 101 (b+1))+2):=by obtain ⟨k,hk⟩:=hL;rw [hk];exact period_funding (dvd_refl _)
  exact (PairFundedModes.funded_ledger pr_17 pr_101 (by decide) ha hb (by decide :0<H) (by decide :H.Coprime (17*101))).mpr
    ⟨by rw [hP],by rw [hQ,hV];omega,(hPay.trans hFund).trans (dvd_mul_right _ _)⟩

theorem concrete:Den (17^10*101*H)=17^8*101 := by
  have hV:v 17 (G 101 (1+1))=1:=by
    rw [show G 101 (1+1)=102 by decide,show (102:ℕ)=17*6 by decide,v_mul (by decide :0<17) (by decide :0<6),show v 17 17=1 from pr_17.factorization_self,show v 17 6=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hL:11∣8+v 17 (G 101 (1+1))+2:=by rw [hV]
  have hQuiet:¬101∣G 17 (8+v 17 (G 101 (1+1))+2):=by
    rw [hV]
    change ¬101∣G 17 11
    have hh:G 17 11=2141993519227:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1)
      exact (G_sub_one 17 11 (by decide)).trans (by norm_num)
    rw [hh];decide
  have hh:=family 8 1 (by decide) (by decide) hL hQuiet
  rw [hV] at hh
  exact hh

/-- The explicit witness contains the genuine cycle 17→2141993519227→5651519→2→17. -/
theorem four_cycle:2141993519227∣G 17 11 ∧ 5651519∣G 2141993519227 2 ∧ 2∣G 5651519 2 ∧ 17∣G 2 8:=by
  have hG:G 17 11=2141993519227:=by apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1);exact (G_sub_one 17 11 (by decide)).trans (by norm_num)
  rw [hG]
  decide
#print axioms family
#print axioms concrete
#print axioms four_cycle
end FourCycle17101
