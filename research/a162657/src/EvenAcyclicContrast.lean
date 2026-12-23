import AllParityPaidPeriod
import RoughResidualCertificate
import PoweredOnlyContrast
namespace EvenAcyclicContrast
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RoughResidualCertificate
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
theorem family_17_41:∀a b:ℕ,0<a→0<b→3∣b+1→∃m:ℕ,0<m∧Den m=17^a*41^b:=by
  have hp:(17:ℕ).Prime:=by decide
  have hq:(41:ℕ).Prime:=by decide
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (by decide :17≠41)
  have hG:G 41 3=1723:=by decide
  have hSig:sig 285163392=759663360:=by
    rw [show (285163392:ℕ)=(1723*431*3)*2^7 by decide,sigmul (by decide : (1723*431*3:ℕ).Coprime (2^7)),sigmul (by decide : (1723*431:ℕ).Coprime 3),sigmul (by decide : (1723:ℕ).Coprime 431),sigprime pr_1723,sigprime pr_431,sigprime pr_3,gpow Nat.prime_two]
    decide
  have hPay:Den 285163392∣G 41 3:=(ResidualPoweredCoupon.paid_iff (by decide :0<285163392) (Gpos _ _ (by decide))).mpr (by rw [hG,hSig];decide)
  have hP:v 17 (sig 285163392)=1:=by
    rw [hSig,show (759663360:ℕ)=17*44686080 by decide,v_mul (by decide :0<17) (by decide :0<44686080),show v 17 17=1 from hp.factorization_self,show v 17 44686080=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬17∣44686080)]
  exact AllParityPaidPeriod.paid_period hp hq (by decide) hg hGate (by decide :0<285163392) (by decide) hPay (by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬41∣759663360)) (by rw [hP];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
#print axioms family_17_41
theorem contrast_17_41:
    (∀x R:ℕ,AcyclicPoweredBank.Bank R → R.Coprime (17*41) → Den R∣G 41 3 → Den (17^x*41^2*R)≠17^39*41^2) ∧
    (∃m:ℕ,0<m∧Den m=17^39*41^2):=by
  refine ⟨?_,family_17_41 39 2 (by decide) (by decide) (by decide)⟩
  intro x R hB hRC hPay
  have hp:(17:ℕ).Prime:=by decide
  have hq:(41:ℕ).Prime:=by decide
  have hG:G 41 3=1723:=by decide
  have hU:∀u∈U1723,¬17∣u:=by decide
  have hQuiet:=quiet1723 hp hU hB (by rwa [hG] at hPay)
  have hP0:v 17 (G 41 (2+1))=0:=by change v 17 (G 41 3)=0;rw [hG];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬17∣1723)
  have hQ:41∣G 17 (39+1):=by
    have hGP:G 17 40=1032373557923781625177112551845724001811045460200:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1)
      exact (G_sub_one 17 40 (by decide)).trans (by norm_num)
    change 41∣G 17 40;rw [hGP];decide
  exact PoweredOnlyContrast.no_fixed_row hp hq (by decide) (by decide) (by decide) (AcyclicPoweredBank.bank_pos hB) hRC hP0 (Nat.factorization_eq_zero_of_not_dvd hQuiet) hQ
#print axioms contrast_17_41
theorem family_17_43:∀a b:ℕ,0<a→0<b→3∣b+1→∃m:ℕ,0<m∧Den m=17^a*43^b:=by
  have hp:(17:ℕ).Prime:=by decide
  have hq:(43:ℕ).Prime:=by decide
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (by decide :17≠43)
  have hG:G 43 3=1893:=by decide
  have hSig:sig 19142016=51571200:=by
    rw [show (19142016:ℕ)=(631*79*3)*2^7 by decide,sigmul (by decide : (631*79*3:ℕ).Coprime (2^7)),sigmul (by decide : (631*79:ℕ).Coprime 3),sigmul (by decide : (631:ℕ).Coprime 79),sigprime pr_631,sigprime pr_79,sigprime pr_3,gpow Nat.prime_two]
    decide
  have hPay:Den 19142016∣G 43 3:=(ResidualPoweredCoupon.paid_iff (by decide :0<19142016) (Gpos _ _ (by decide))).mpr (by rw [hG,hSig];decide)
  have hP:v 17 (sig 19142016)=1:=by
    rw [hSig,show (51571200:ℕ)=17*3033600 by decide,v_mul (by decide :0<17) (by decide :0<3033600),show v 17 17=1 from hp.factorization_self,show v 17 3033600=0 from Nat.factorization_eq_zero_of_not_dvd (by decide :¬17∣3033600)]
  exact AllParityPaidPeriod.paid_period hp hq (by decide) hg hGate (by decide :0<19142016) (by decide) hPay (by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬43∣51571200)) (by rw [hP];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
#print axioms family_17_43
theorem contrast_17_43:
    (∀x R:ℕ,AcyclicPoweredBank.Bank R → R.Coprime (17*43) → Den R∣G 43 3 → Den (17^x*43^2*R)≠17^20*43^2) ∧
    (∃m:ℕ,0<m∧Den m=17^20*43^2):=by
  refine ⟨?_,family_17_43 20 2 (by decide) (by decide) (by decide)⟩
  intro x R hB hRC hPay
  have hp:(17:ℕ).Prime:=by decide
  have hq:(43:ℕ).Prime:=by decide
  have hG:G 43 3=1893:=by decide
  have hU:∀u∈U1893,¬17∣u:=by decide
  have hQuiet:=quiet1893 hp hU hB (by rwa [hG] at hPay)
  have hP0:v 17 (G 43 (2+1))=0:=by change v 17 (G 43 3)=0;rw [hG];exact Nat.factorization_eq_zero_of_not_dvd (by decide :¬17∣1893)
  have hQ:43∣G 17 (20+1):=by
    have hGP:G 17 21=4318245869563045805051701:=by
      apply Nat.eq_of_mul_eq_mul_left (by decide :0<17-1)
      exact (G_sub_one 17 21 (by decide)).trans (by norm_num)
    change 43∣G 17 21;rw [hGP];decide
  exact PoweredOnlyContrast.no_fixed_row hp hq (by decide) (by decide) (by decide) (AcyclicPoweredBank.bank_pos hB) hRC hP0 (Nat.factorization_eq_zero_of_not_dvd hQuiet) hQ
#print axioms contrast_17_43
end EvenAcyclicContrast
