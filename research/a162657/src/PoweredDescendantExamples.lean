import MixedDyadicWalk
import FuelModPower
namespace PoweredDescendantExamples
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem pr_2 : (2:ℕ).Prime := by decide
theorem pr_3 : (3:ℕ).Prime := by decide
theorem pr_5 : (5:ℕ).Prime := by decide
theorem pr_7 : (7:ℕ).Prime := by decide
theorem pr_11 : (11:ℕ).Prime := by decide
theorem pr_13 : (13:ℕ).Prime := by decide
theorem pr_19 : (19:ℕ).Prime := by decide
theorem pr_37 : (37:ℕ).Prime := by decide
theorem pr_73 : (73:ℕ).Prime := by decide
theorem pr_97 : (97:ℕ).Prime := by decide
theorem pr_149 : (149:ℕ).Prime := by decide
theorem pr_193 : (193:ℕ).Prime := by decide
theorem pr_751 : (751:ℕ).Prime := by decide
theorem pr_1801 : (1801:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=11) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^3)*(3^2)*(5^2):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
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
theorem pr_1394714501 : (1394714501:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=32) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(5^3)*(97^1)*(149^1)*(193^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((h|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=97:=(Nat.prime_dvd_prime_iff_eq hq pr_97).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=149:=(Nat.prime_dvd_prime_iff_eq hq pr_149).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=193:=(Nat.prime_dvd_prime_iff_eq hq pr_193).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_153436090543 : (153436090543:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=39) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(7^1)*(37^1)*(73^1)*(751^1)*(1801^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=7:=(Nat.prime_dvd_prime_iff_eq hq pr_7).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=37:=(Nat.prime_dvd_prime_iff_eq hq pr_37).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=73:=(Nat.prime_dvd_prime_iff_eq hq pr_73).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=751:=(Nat.prime_dvd_prime_iff_eq hq pr_751).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=1801:=(Nat.prime_dvd_prime_iff_eq hq pr_1801).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem family_19_73 : ∀a b:ℕ,0<a→0<b→7∣b+1→∃m:ℕ,0<m∧Den m=19^a*73^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_19 pr_73 (by decide :19≠73)
  have hG:G 73 7=153436090543:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<73-1)
    exact (G_sub_one 73 7 (by decide)).trans (by norm_num)
  have hSig:sig 121=133:=by
    rw [show (121:ℕ)=11^2 by decide,gpow pr_11]
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<11-1)
    exact (G_sub_one 11 3 (by decide)).trans (by norm_num)
  have hPay:Den 121∣153436090543+1:=(ResidualPoweredCoupon.paid_iff (by decide :0<121) (by decide :0<153436090543+1)).mpr (dvd_mul_of_dvd_left (by decide :121∣153436090543+1) _)
  have hQ:v 73 (sig 121)=0:=by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬73∣133)
  have hP:v 19 (sig 121)=1:=by
    rw [hSig,show (133:ℕ)=19*7 by decide,v_mul (by decide :0<19) (by decide :0<7),show v 19 19=1 from pr_19.factorization_self,show v 19 7=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬19∣7)]
  exact DescendantSteering.powered_descendant_period pr_19 pr_73 (by decide) (by decide) (by decide) hg hGate pr_153436090543
    (by decide) (by decide) (by decide) (by rw [hG])
    (Nat.factorization_eq_zero_of_not_dvd (by decide :¬73∣153436090543+1)) (show 0<121 by decide) (by decide) (by decide) (by decide) hPay hQ
    (by rw [hP];exact Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega))
#print axioms family_19_73
theorem family_13_193 : ∀a b:ℕ,0<a→0<b→5∣b+1→∃m:ℕ,0<m∧Den m=13^a*193^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_13 pr_193 (by decide :13≠193)
  have hG:G 193 5=1394714501:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<193-1)
    exact (G_sub_one 193 5 (by decide)).trans (by norm_num)
  have hSig:sig 9=13:=by
    rw [show (9:ℕ)=3^2 by decide,gpow pr_3]
    apply Nat.eq_of_mul_eq_mul_left (by decide :0<3-1)
    exact (G_sub_one 3 3 (by decide)).trans (by norm_num)
  have hPay:Den 9∣1394714501+1:=(ResidualPoweredCoupon.paid_iff (by decide :0<9) (by decide :0<1394714501+1)).mpr (dvd_mul_of_dvd_left (by decide :9∣1394714501+1) _)
  have hQ:v 193 (sig 9)=0:=by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬193∣13)
  have hP:v 13 (sig 9)=1:=by
    rw [hSig,show (13:ℕ)=13*1 by decide,v_mul (by decide :0<13) (by decide :0<1),show v 13 13=1 from pr_13.factorization_self,show v 13 1=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬13∣1)]
  exact DescendantSteering.powered_descendant_period pr_13 pr_193 (by decide) (by decide) (by decide) hg hGate pr_1394714501
    (by decide) (by decide) (by decide) (by rw [hG])
    (Nat.factorization_eq_zero_of_not_dvd (by decide :¬193∣1394714501+1)) (show 0<9 by decide) (by decide) (by decide) (by decide) hPay hQ
    (by rw [hP];exact Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega))
#print axioms family_13_193
end PoweredDescendantExamples
