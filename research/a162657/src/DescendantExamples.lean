import DescendantSteering
import FuelModPower
namespace DescendantExamples
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 10000
theorem pr_2 : (2:ℕ).Prime := by decide
theorem pr_3 : (3:ℕ).Prime := by decide
theorem pr_5 : (5:ℕ).Prime := by decide
theorem pr_7 : (7:ℕ).Prime := by decide
theorem pr_11 : (11:ℕ).Prime := by decide
theorem pr_13 : (13:ℕ).Prime := by decide
theorem pr_17 : (17:ℕ).Prime := by decide
theorem pr_19 : (19:ℕ).Prime := by decide
theorem pr_31 : (31:ℕ).Prime := by decide
theorem pr_37 : (37:ℕ).Prime := by decide
theorem pr_53 : (53:ℕ).Prime := by decide
theorem pr_67 : (67:ℕ).Prime := by decide
theorem pr_101 : (101:ℕ).Prime := by decide
theorem pr_131 : (131:ℕ).Prime := by decide
theorem pr_179 : (179:ℕ).Prime := by decide
theorem pr_331 : (331:ℕ).Prime := by decide
theorem pr_463 : (463:ℕ).Prime := by decide
theorem pr_1601 : (1601:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^6)*(5^2):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_2011 : (2011:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=12) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^1)*(5^1)*(67^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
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
  · have he:q=67:=(Nat.prime_dvd_prime_iff_eq hq pr_67).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_3203 : (3203:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=13) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(1601^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=1601:=(Nat.prime_dvd_prime_iff_eq hq pr_1601).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_3851 : (3851:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=13) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(5^2)*(7^1)*(11^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5:=(Nat.prime_dvd_prime_iff_eq hq pr_5).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=7:=(Nat.prime_dvd_prime_iff_eq hq pr_7).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=11:=(Nat.prime_dvd_prime_iff_eq hq pr_11).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_5581 : (5581:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=6) (f:=14) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^2)*(5^1)*(31^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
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
  · have he:q=31:=(Nat.prime_dvd_prime_iff_eq hq pr_31).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_7877 : (7877:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=14) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(11^1)*(179^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=11:=(Nat.prime_dvd_prime_iff_eq hq pr_11).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=179:=(Nat.prime_dvd_prime_iff_eq hq pr_179).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_28729 : (28729:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=22) (f:=16) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^3)*(3^3)*(7^1)*(19^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((h|h)|h)|h)|h)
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
  · have he:q=19:=(Nat.prime_dvd_prime_iff_eq hq pr_19).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_44843 : (44843:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=5) (f:=17) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(7^1)*(3203^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((h|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=7:=(Nat.prime_dvd_prime_iff_eq hq pr_7).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3203:=(Nat.prime_dvd_prime_iff_eq hq pr_3203).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_568939957 : (568939957:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=2) (f:=31) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^2)*(3^1)*(13^1)*(463^1)*(7877^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with (((((h|h)|h)|h)|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3:=(Nat.prime_dvd_prime_iff_eq hq pr_3).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=13:=(Nat.prime_dvd_prime_iff_eq hq pr_13).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=463:=(Nat.prime_dvd_prime_iff_eq hq pr_463).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=7877:=(Nat.prime_dvd_prime_iff_eq hq pr_7877).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_917087137 : (917087137:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=5) (f:=31) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^5)*(3^1)*(7^2)*(19^1)*(31^1)*(331^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((((h|h)|h)|h)|h)|h)|h)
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
  · have he:q=19:=(Nat.prime_dvd_prime_iff_eq hq pr_19).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=31:=(Nat.prime_dvd_prime_iff_eq hq pr_31).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=331:=(Nat.prime_dvd_prime_iff_eq hq pr_331).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_9103039313 : (9103039313:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=3) (f:=35) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^4)*(568939957^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((h|h)|h)
  · exact False.elim (hq.not_dvd_one h)
  · have he:q=2:=(Nat.prime_dvd_prime_iff_eq hq pr_2).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=568939957:=(Nat.prime_dvd_prime_iff_eq hq pr_568939957).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
theorem pr_178250690949465223 : (178250690949465223:ℕ).Prime := by
  apply FuelModPower.prime_from_fuel_order (g:=5) (f:=59) (by decide) (by decide) (by decide) (by decide)
  intro q hq hd
  have hD:q∣(1:ℕ)*(2^1)*(3^3)*(11^1)*(53^1)*(131^1)*(2011^1)*(3851^1)*(5581^1):=by convert hd using 1 <;> norm_num
  simp only [hq.dvd_mul] at hD
  rcases hD with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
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
  · have he:q=53:=(Nat.prime_dvd_prime_iff_eq hq pr_53).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=131:=(Nat.prime_dvd_prime_iff_eq hq pr_131).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=2011:=(Nat.prime_dvd_prime_iff_eq hq pr_2011).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=3851:=(Nat.prime_dvd_prime_iff_eq hq pr_3851).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
  · have he:q=5581:=(Nat.prime_dvd_prime_iff_eq hq pr_5581).mp (hq.dvd_of_dvd_pow h)
    subst q
    decide
namespace pair_13_31
theorem row : G 31 7=917087137 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide :0<31-1)
  exact (G_sub_one 31 7 (by decide)).trans (by norm_num)
theorem walk0 : ResidualWalk.Walk 13 31 (G 31 7) 0 1 := ResidualWalk.Walk.base
theorem sig0 : sig 1=1 := by simp [sig]
theorem sig1 : sig 917087137=917087138 := by
  rw [show (917087137:ℕ)=1*917087137 by norm_num,sigmul (by decide : (1:ℕ).Coprime 917087137),sig0,sigprime pr_917087137]
theorem walk1 : ResidualWalk.Walk 13 31 (G 31 7) 1 917087137 := by
  have hPay:Den 917087137∣(G 31 7*sig 1)/1:=by
    rw [row,sig0,show (917087137:ℕ)*1/1=917087137 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<917087137) (by decide :0<917087137)).mpr (dvd_mul_of_dvd_left (by decide :917087137∣917087137) _)
  have hQ:v 31 (sig 917087137)≤1:=by rw [sigprime pr_917087137,show v 31 (917087137+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬31∣917087137+1)];omega
  have hh:=ResidualWalk.Walk.step walk0 (H:=917087137) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_917087137 (by decide))
  exact hh
theorem sig2 : sig 26346996358873=26347913474740 := by
  rw [show (26346996358873:ℕ)=917087137*28729 by norm_num,sigmul (by decide : (917087137:ℕ).Coprime 28729),sig1,sigprime pr_28729]
theorem walk2 : ResidualWalk.Walk 13 31 (G 31 7) 2 26346996358873 := by
  have hPay:Den 28729∣(G 31 7*sig 917087137)/917087137:=by
    rw [row,sig1,show (917087137:ℕ)*917087138/917087137=917087138 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<28729) (by decide :0<917087138)).mpr (dvd_mul_of_dvd_left (by decide :28729∣917087138) _)
  have hQ:v 31 (sig 28729)≤1:=by rw [sigprime pr_28729,show v 31 (28729+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬31∣28729+1)];omega
  have hh:=ResidualWalk.Walk.step walk1 (H:=28729) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_28729 (by decide))
  exact hh
theorem family : ∀a b:ℕ,0<a→0<b→7∣b+1→∃m:ℕ,0<m∧Den m=13^a*31^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_13 pr_31 (by decide :13≠31)
  have hQ:v 31 (sig 26346996358873)=0:=by rw [sig2];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬31∣26347913474740)
  have hV:v 13 (sig 26346996358873)=2:=by
    rw [sig2]
    apply le_antisymm
    · by_contra h;have hD: 13^3∣26347913474740:=(pr_13.pow_dvd_iff_le_factorization (by decide :(26347913474740:ℕ)≠0)).mpr (show 3≤v 13 26347913474740 by omega);exact (by decide :¬13^3∣26347913474740) hD
    · exact (pr_13.pow_dvd_iff_le_factorization (by decide :(26347913474740:ℕ)≠0)).mp (by decide :13^2∣26347913474740)
  have hP:¬g∣v 13 (sig 26346996358873):=by
    rw [hV];intro hh
    have hh2: 31∣G 13 2:=(hGate _).mpr hh
    have hG:G 13 2=14:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<13-1)
      exact (G_sub_one 13 2 (by decide)).trans (by norm_num)
    rw [hG] at hh2
    exact (by decide :¬31∣14) hh2
  exact DescendantSteering.walk_period pr_13 pr_31 (by decide) (by decide) (by decide) hg hGate walk2 hQ hP
#print axioms family
end pair_13_31
namespace pair_17_53
theorem row : G 53 11=178250690949465223 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide :0<53-1)
  exact (G_sub_one 53 11 (by decide)).trans (by norm_num)
theorem walk0 : ResidualWalk.Walk 17 53 (G 53 11) 0 1 := ResidualWalk.Walk.base
theorem sig0 : sig 1=1 := by simp [sig]
theorem sig1 : sig 178250690949465223=178250690949465224 := by
  rw [show (178250690949465223:ℕ)=1*178250690949465223 by norm_num,sigmul (by decide : (1:ℕ).Coprime 178250690949465223),sig0,sigprime pr_178250690949465223]
theorem walk1 : ResidualWalk.Walk 17 53 (G 53 11) 1 178250690949465223 := by
  have hPay:Den 178250690949465223∣(G 53 11*sig 1)/1:=by
    rw [row,sig0,show (178250690949465223:ℕ)*1/1=178250690949465223 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<178250690949465223) (by decide :0<178250690949465223)).mpr (dvd_mul_of_dvd_left (by decide :178250690949465223∣178250690949465223) _)
  have hQ:v 53 (sig 178250690949465223)≤1:=by rw [sigprime pr_178250690949465223,show v 53 (178250690949465223+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣178250690949465223+1)];omega
  have hh:=ResidualWalk.Walk.step walk0 (H:=178250690949465223) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_178250690949465223 (by decide))
  exact hh
theorem sig2 : sig 1622623047282395221295311799=1622623047460645921347816336 := by
  rw [show (1622623047282395221295311799:ℕ)=178250690949465223*9103039313 by norm_num,sigmul (by decide : (178250690949465223:ℕ).Coprime 9103039313),sig1,sigprime pr_9103039313]
theorem walk2 : ResidualWalk.Walk 17 53 (G 53 11) 2 1622623047282395221295311799 := by
  have hPay:Den 9103039313∣(G 53 11*sig 178250690949465223)/178250690949465223:=by
    rw [row,sig1,show (178250690949465223:ℕ)*178250690949465224/178250690949465223=178250690949465224 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<9103039313) (by decide :0<178250690949465224)).mpr (dvd_mul_of_dvd_left (by decide :9103039313∣178250690949465224) _)
  have hQ:v 53 (sig 9103039313)≤1:=by rw [sigprime pr_9103039313,show v 53 (9103039313+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣9103039313+1)];omega
  have hh:=ResidualWalk.Walk.step walk1 (H:=9103039313) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_9103039313 (by decide))
  exact hh
theorem sig3 : sig 72763285309284448908545667002557=72764907940325205696921475771584 := by
  rw [show (72763285309284448908545667002557:ℕ)=1622623047282395221295311799*44843 by norm_num,sigmul (by decide : (1622623047282395221295311799:ℕ).Coprime 44843),sig2,sigprime pr_44843]
theorem walk3 : ResidualWalk.Walk 17 53 (G 53 11) 3 72763285309284448908545667002557 := by
  have hPay:Den 44843∣(G 53 11*sig 1622623047282395221295311799)/1622623047282395221295311799:=by
    rw [row,sig2,show (178250690949465223:ℕ)*1622623047460645921347816336/1622623047282395221295311799=178250690969046672 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<44843) (by decide :0<178250690969046672)).mpr (dvd_mul_of_dvd_left (by decide :44843∣178250690969046672) _)
  have hQ:v 53 (sig 44843)≤1:=by rw [sigprime pr_44843,show v 53 (44843+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣44843+1)];omega
  have hh:=ResidualWalk.Walk.step walk2 (H:=44843) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_44843 (by decide))
  exact hh
theorem sig4 : sig 7349091816237729339763112367258257=7422020609913170981085990528701568 := by
  rw [show (7349091816237729339763112367258257:ℕ)=72763285309284448908545667002557*101 by norm_num,sigmul (by decide : (72763285309284448908545667002557:ℕ).Coprime 101),sig3,sigprime pr_101]
theorem walk4 : ResidualWalk.Walk 17 53 (G 53 11) 4 7349091816237729339763112367258257 := by
  have hPay:Den 101∣(G 53 11*sig 72763285309284448908545667002557)/72763285309284448908545667002557:=by
    rw [row,sig3,show (178250690949465223:ℕ)*72764907940325205696921475771584/72763285309284448908545667002557=178254665963827776 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<101) (by decide :0<178254665963827776)).mpr (dvd_mul_of_dvd_left (by decide :101∣178254665963827776) _)
  have hQ:v 53 (sig 101)≤1:=by rw [sigprime pr_101,show v 53 (101+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣101+1)];omega
  have hh:=ResidualWalk.Walk.step walk3 (H:=101) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_101 (by decide))
  exact hh
theorem family : ∀a b:ℕ,0<a→0<b→11∣b+1→∃m:ℕ,0<m∧Den m=17^a*53^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_17 pr_53 (by decide :17≠53)
  have hQ:v 53 (sig 7349091816237729339763112367258257)=0:=by rw [sig4];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣7422020609913170981085990528701568)
  have hV:v 17 (sig 7349091816237729339763112367258257)=1:=by
    rw [sig4]
    apply le_antisymm
    · by_contra h;have hD: 17^2∣7422020609913170981085990528701568:=(pr_17.pow_dvd_iff_le_factorization (by decide :(7422020609913170981085990528701568:ℕ)≠0)).mpr (show 2≤v 17 7422020609913170981085990528701568 by omega);exact (by decide :¬17^2∣7422020609913170981085990528701568) hD
    · exact (pr_17.pow_dvd_iff_le_factorization (by decide :(7422020609913170981085990528701568:ℕ)≠0)).mp (by decide :17^1∣7422020609913170981085990528701568)
  have hP:¬g∣v 17 (sig 7349091816237729339763112367258257):=by
    rw [hV];intro hh
    have hh2: 53∣G 17 1:=(hGate _).mpr hh
    have hG:G 17 1=1:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1)
      exact (G_sub_one 17 1 (by decide)).trans (by norm_num)
    rw [hG] at hh2
    exact (by decide :¬53∣1) hh2
  exact DescendantSteering.walk_period pr_17 pr_53 (by decide) (by decide) (by decide) hg hGate walk4 hQ hP
#print axioms family
end pair_17_53
namespace pair_37_53
theorem row : G 53 11=178250690949465223 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide :0<53-1)
  exact (G_sub_one 53 11 (by decide)).trans (by norm_num)
theorem walk0 : ResidualWalk.Walk 37 53 (G 53 11) 0 1 := ResidualWalk.Walk.base
theorem sig0 : sig 1=1 := by simp [sig]
theorem sig1 : sig 178250690949465223=178250690949465224 := by
  rw [show (178250690949465223:ℕ)=1*178250690949465223 by norm_num,sigmul (by decide : (1:ℕ).Coprime 178250690949465223),sig0,sigprime pr_178250690949465223]
theorem walk1 : ResidualWalk.Walk 37 53 (G 53 11) 1 178250690949465223 := by
  have hPay:Den 178250690949465223∣(G 53 11*sig 1)/1:=by
    rw [row,sig0,show (178250690949465223:ℕ)*1/1=178250690949465223 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<178250690949465223) (by decide :0<178250690949465223)).mpr (dvd_mul_of_dvd_left (by decide :178250690949465223∣178250690949465223) _)
  have hQ:v 53 (sig 178250690949465223)≤1:=by rw [sigprime pr_178250690949465223,show v 53 (178250690949465223+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣178250690949465223+1)];omega
  have hh:=ResidualWalk.Walk.step walk0 (H:=178250690949465223) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_178250690949465223 (by decide))
  exact hh
theorem sig2 : sig 1622623047282395221295311799=1622623047460645921347816336 := by
  rw [show (1622623047282395221295311799:ℕ)=178250690949465223*9103039313 by norm_num,sigmul (by decide : (178250690949465223:ℕ).Coprime 9103039313),sig1,sigprime pr_9103039313]
theorem walk2 : ResidualWalk.Walk 37 53 (G 53 11) 2 1622623047282395221295311799 := by
  have hPay:Den 9103039313∣(G 53 11*sig 178250690949465223)/178250690949465223:=by
    rw [row,sig1,show (178250690949465223:ℕ)*178250690949465224/178250690949465223=178250690949465224 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<9103039313) (by decide :0<178250690949465224)).mpr (dvd_mul_of_dvd_left (by decide :9103039313∣178250690949465224) _)
  have hQ:v 53 (sig 9103039313)≤1:=by rw [sigprime pr_9103039313,show v 53 (9103039313+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣9103039313+1)];omega
  have hh:=ResidualWalk.Walk.step walk1 (H:=9103039313) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_9103039313 (by decide))
  exact hh
theorem sig3 : sig 72763285309284448908545667002557=72764907940325205696921475771584 := by
  rw [show (72763285309284448908545667002557:ℕ)=1622623047282395221295311799*44843 by norm_num,sigmul (by decide : (1622623047282395221295311799:ℕ).Coprime 44843),sig2,sigprime pr_44843]
theorem walk3 : ResidualWalk.Walk 37 53 (G 53 11) 3 72763285309284448908545667002557 := by
  have hPay:Den 44843∣(G 53 11*sig 1622623047282395221295311799)/1622623047282395221295311799:=by
    rw [row,sig2,show (178250690949465223:ℕ)*1622623047460645921347816336/1622623047282395221295311799=178250690969046672 by norm_num]
    exact (ResidualPoweredCoupon.paid_iff (by decide :0<44843) (by decide :0<178250690969046672)).mpr (dvd_mul_of_dvd_left (by decide :44843∣178250690969046672) _)
  have hQ:v 53 (sig 44843)≤1:=by rw [sigprime pr_44843,show v 53 (44843+1)=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣44843+1)];omega
  have hh:=ResidualWalk.Walk.step walk2 (H:=44843) (by decide) (by decide) (by decide) (by decide) hPay hQ (RootPairCoupon.prime_even_sigma pr_44843 (by decide))
  exact hh
theorem family : ∀a b:ℕ,0<a→0<b→11∣b+1→∃m:ℕ,0<m∧Den m=37^a*53^b:=by
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate pr_37 pr_53 (by decide :37≠53)
  have hQ:v 53 (sig 72763285309284448908545667002557)=0:=by rw [sig3];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬53∣72764907940325205696921475771584)
  have hV:v 37 (sig 72763285309284448908545667002557)=1:=by
    rw [sig3]
    apply le_antisymm
    · by_contra h;have hD: 37^2∣72764907940325205696921475771584:=(pr_37.pow_dvd_iff_le_factorization (by decide :(72764907940325205696921475771584:ℕ)≠0)).mpr (show 2≤v 37 72764907940325205696921475771584 by omega);exact (by decide :¬37^2∣72764907940325205696921475771584) hD
    · exact (pr_37.pow_dvd_iff_le_factorization (by decide :(72764907940325205696921475771584:ℕ)≠0)).mp (by decide :37^1∣72764907940325205696921475771584)
  have hP:¬g∣v 37 (sig 72763285309284448908545667002557):=by
    rw [hV];intro hh
    have hh2: 53∣G 37 1:=(hGate _).mpr hh
    have hG:G 37 1=1:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<37-1)
      exact (G_sub_one 37 1 (by decide)).trans (by norm_num)
    rw [hG] at hh2
    exact (by decide :¬53∣1) hh2
  exact DescendantSteering.walk_period pr_37 pr_53 (by decide) (by decide) (by decide) hg hGate walk3 hQ hP
#print axioms family
end pair_37_53
end DescendantExamples
