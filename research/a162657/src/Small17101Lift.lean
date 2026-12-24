import SourceFundedLift
import SmallSmoothCatalogue
namespace Small17101Lift
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformOddTowerSize UniformPoweredDescendantSteering
set_option maxHeartbeats 9000000

theorem sigH:sig 499840=1321920:=by
  rw [show (499840:ℕ)=2^7*5^1*11^1*71^1 by decide,
      sigmul (by decide : (2^7*5^1*11^1:ℕ).Coprime (71^1)),
      sigmul (by decide : (2^7*5^1:ℕ).Coprime (11^1)),
      sigmul (by decide : ((2:ℕ)^7).Coprime (5^1)),
      gpow Nat.prime_two,gpow (by decide:(5:ℕ).Prime),
      gpow (by decide:(11:ℕ).Prime),gpow (by decide:(71:ℕ).Prime)]
  decide

theorem denH:Den 499840=1562:=
  SmallSmoothCatalogue.den_of_exact (by decide) (g:=320) (A:=4131) (by decide)
    (by decide) (by rw [sigH]) (by decide)

theorem credit17:v 17 (sig 499840)=1:=by
  rw [sigH,show (1321920:ℕ)=17*77760 by decide,v_mul (by decide:0<(17:ℕ)) (by decide:0<(77760:ℕ)),
      show v 17 17=1 from (by decide:(17:ℕ).Prime).factorization_self,
      show v 17 77760=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]

theorem credit101:v 101 (sig 499840)=0:=by
  rw [sigH]
  exact Nat.factorization_eq_zero_of_not_dvd (by decide)

theorem gate17:∀L:ℕ,17∣G 101 L↔2∣L:=by
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate (by decide:(101:ℕ).Prime) (by decide:(17:ℕ).Prime) (by decide:101≠(17:ℕ))
  have hD:d∣2:=(hGate 2).mp (by decide)
  have he:d=2:=by have hh:=Nat.le_of_dvd (by decide:0<(2:ℕ)) hD;omega
  simpa [he] using hGate

theorem gate101:∀L:ℕ,101∣G 17 L↔10∣L:=by
  obtain ⟨d,hd,hGate⟩:=OneCarrierWindow.exact_gate (by decide:(17:ℕ).Prime) (by decide:(101:ℕ).Prime) (by decide:17≠(101:ℕ))
  have hD:d∣10:=(hGate 10).mp (by decide)
  have hLe:d≤10:=Nat.le_of_dvd (by decide:0<(10:ℕ)) hD
  have he:d=10:=by
    interval_cases d <;> norm_num at hD <;> try rfl
    all_goals first | exact False.elim ((by decide:¬101∣G 17 2) ((hGate 2).mpr (by decide))) | exact False.elim ((by decide:¬101∣G 17 5) ((hGate 5).mpr (by decide)))
  simpa [he] using hGate

theorem c101:v 101 (G 17 10)=1:=by
  have hG:G 17 10=101*1247520978:=by decide
  rw [hG,v_mul (by decide:0<(101:ℕ)) (by decide:0<(1247520978:ℕ)),
    show v 101 101=1 from (by decide:(101:ℕ).Prime).factorization_self,
    show v 101 1247520978=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]

theorem lift_credit (k:ℕ):v 101 (G 17 (8+10*k+2))=1+v 101 (k+1):=by
  have hE:8+10*k+2=10*(k+1):=by ring
  rw [hE]
  have hh:=carry_active (by decide:(101:ℕ).Prime) (by decide:101≠(2:ℕ))
    (by decide:1<(17:ℕ)) (by decide:0<(10:ℕ)) (by positivity:0<10*(k+1))
    (by decide:101∣G 17 10) (dvd_mul_right 10 (k+1))
  rw [Nat.mul_div_cancel_left _ (by decide:0<(10:ℕ)),c101] at hh
  exact hh

/-- Every b in one explicit parity family, for each a=8 mod 10.
The helper denominator is only 1562, paid by the 17-row rather
than the 101-row. Unlike the previous giant witness this is
a small reusable four-prime coupon. -/
theorem family {k b:ℕ} (hb:0<b) (hParity:Odd (b+v 101 (k+1))):
    ∃m:ℕ,0<m∧Den m=17^(8+10*k)*101^b:=by
  apply SourceFundedLift.source_coupon (H:=499840) (d:=10)
    (by decide) (by decide) (by decide) (by omega) hb (by decide) (by decide)
  · rw [denH];decide
  · rw [credit17,show 8+10*k+1+1=10*(k+1) by ring]
    exact dvd_mul_right _ _
  · rw [credit17,credit101,lift_credit,add_zero,gate17]
    have hOdd:=Nat.odd_iff.mp hParity
    omega

/-- Combining the small coupon with the helper-free mode gives
every positive b whenever the 101-adic valuation of k+1 is
even. In particular the previously difficult exponent a=18
is covered for every b, not only the previously searched b=1. -/
theorem full_tower {k:ℕ} (hEven:Even (v 101 (k+1))) :
    ∀b:ℕ,0<b→∃m:ℕ,0<m∧Den m=17^(8+10*k)*101^b:=by
  intro b hb
  by_cases h:Odd b
  · exact family hb (h.add_even hEven)
  · have hEvenB:Even b:=Nat.not_odd_iff_even.mp h
    have hQ:¬101∣G 17 (8+10*k+1):=by
      rw [gate101]
      omega
    have hP:¬17∣G 101 (b+1):=by
      rw [gate17]
      obtain ⟨t,ht⟩:=hEvenB
      omega
    refine ⟨17^(8+10*k)*101^b,by positivity,?_⟩
    exact ShallowPairBox.ledger_to_den (by decide) (by decide) (by decide)
      (by have hh:v 17 (G 101 (b+1))=0:=Nat.factorization_eq_zero_of_not_dvd hP;omega)
      (by have hh:v 101 (G 17 (8+10*k+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQ;omega)

theorem eighteen_all (b:ℕ) (hb:0<b):∃m:ℕ,0<m∧Den m=17^18*101^b:=by
  have hV:v 101 2=0:=Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hEven:Even (v 101 (1+1)):=by rw [show 1+1=2 by decide,hV];decide
  simpa using full_tower (k:=1) hEven b hb

#print axioms family
#print axioms full_tower
#print axioms eighteen_all
end Small17101Lift
