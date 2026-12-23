import PairFundedModes
import UniformPoweredDescendantSteering
namespace ProperGateCoupon
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid UniformPoweredDescendantSteering
set_option maxHeartbeats 6000000

/-- To solve every receiver exponent a for a fixed source exponent b,
one does NOT need a complete menu modulo the q-return gate e. Away
from the bad phase no helper is needed. On the bad phase, one coupon
financed by a proper divisor d of e, with credit j divisible by d but
not e, shifts away from the gate. Pooled stocks are allowed. -/
theorem all_receivers {p q b d e j H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hb:0<b) (hGate:∀l,q∣G p l↔e∣l)
    (hd:d∣e) (hj:d∣j) (hChange:¬e∣j)
    (hH:0<H) (hC:H.Coprime (p*q)) (hP:v p (sig H)=j) (hQ:v q (sig H)=0)
    (hPay:Den H∣G p d*G q (b+1)):
    ∀a:ℕ,0<a→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a ha
  let C:=v p (G q (b+1))
  by_cases h:e∣a+C+1
  · let x:=a+C+j
    have hLen:d∣x+1:=by
      have hd':d∣a+C+1:=hd.trans h
      simpa [x,add_assoc,add_comm j 1] using Nat.dvd_add hd' hj
    have hQuiet:¬e∣x+1:=by
      intro hh
      have hJ:=Nat.dvd_sub hh h
      have he:x+1-(a+C+1)=j:=by unfold x;omega
      rw [he] at hJ
      exact hChange hJ
    have hV:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>hQuiet ((hGate _).mp hh))
    have hG:G p d∣G p (x+1):=by
      obtain ⟨k,hk⟩:=hLen
      rw [hk]
      exact period_funding (dvd_refl _)
    refine ⟨p^x*q^b*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,?_⟩
    apply (PairFundedModes.funded_ledger hp hq hpq ha hb hH hC).mpr
    exact ⟨by simp [x,C,hP],by simp [hQ,hV],hPay.trans (Nat.mul_dvd_mul_right hG _)⟩
  · let x:=a+C
    have hV:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun hh=>h ((hGate _).mp hh))
    exact ⟨p^x*q^b,Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _),
      ShallowPairBox.ledger_to_den hp hq (ne_of_lt hpq) rfl (by simp [hV])⟩

#print axioms all_receivers
end ProperGateCoupon
