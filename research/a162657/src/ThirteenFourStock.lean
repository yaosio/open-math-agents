import UniformPoweredDescendantSteering
namespace ThirteenFourStock
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open UniformPoweredDescendantSteering
set_option maxHeartbeats 6000000

def H:ℕ:=2^3*3^2*5
theorem hSig:sig H=1170:=by
  unfold H
  rw [sigmul (by decide : (2^3*3^2:ℕ).Coprime 5),
    sigmul (by decide : (2^3:ℕ).Coprime (3^2)),
    gpow Nat.prime_two,gpow (by decide : (3:ℕ).Prime),sigprime (by decide : (5:ℕ).Prime)]
  decide

theorem q_avoids {q:ℕ} (hq:q.Prime) (h:13<q):
    ¬q∣H ∧ ¬q∣1170:=by
  have h2:¬q∣2:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3:¬q∣3:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h5:¬q∣5:=Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h13:¬q∣13:=Nat.not_dvd_of_pos_of_lt (by decide) h
  constructor
  · rw [show H=2*2*2*3*3*5 by decide]
    simp only [Nat.Prime.dvd_mul hq,h2,h3,h5,or_self,not_false_eq_true]
  · rw [show (1170:ℕ)=2*3*3*5*13 by decide]
    simp only [Nat.Prime.dvd_mul hq,h2,h3,h5,h13,or_self,not_false_eq_true]

/-- A single four-unit stock funds all a and odd b, uniformly for
EVERY prime q>13 with q ≡ −1 mod 4. No fixed helper bank search
or additional assumptions on q. -/
theorem family {q a b:ℕ} (hq:q.Prime) (hpq:13<q) (ha:0<a) (hb:0<b)
    (hq4:4∣q+1) (hb2:2∣b+1):∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  have hp:(13:ℕ).Prime:=by decide
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hC:H.Coprime (13*q):=Nat.coprime_mul_iff_right.mpr
    ⟨by decide,((hq.coprime_iff_not_dvd).mpr (q_avoids hq hpq).1).symm⟩
  have hVQ:v q (sig H)=0:=by rw [hSig];exact Nat.factorization_eq_zero_of_not_dvd (q_avoids hq hpq).2
  have hVP:v 13 (sig H)=1:=by
    rw [hSig,show (1170:ℕ)=13*90 by decide,v_mul (by decide :0<13) (by decide :0<90),
      show v 13 13=1 from hp.factorization_self,show v 13 90=0 from Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hD:Den H=4:=by
    unfold Den
    rw [den_gcd (by decide :0<H),hSig]
    decide
  have hFund:Den H∣G q (b+1):=by
    rw [hD]
    have hG:G q 2=q+1:=by simp [G]
    have hd:G q 2∣G q (b+1):=by
      obtain ⟨k,hk⟩:=hb2
      rw [hk]
      exact period_funding (dvd_refl _)
    exact (show 4∣G q 2 by rwa [hG]).trans hd
  have hSig1:sig 1=1:=by simp [sig]
  have hVQ1:v q (sig 1)=0:=by rw [hSig1];simp [v]
  have hVP1:v 13 (sig 1)=0:=by rw [hSig1];simp [v]
  have hDiff:v 13 (sig 1)%g≠v 13 (sig H)%g:=by
    rw [hVP1,hVP,Nat.zero_mod,Nat.mod_eq_of_lt (by omega :1<g)]
    decide
  have hPay:Den 1∣G q (b+v q (sig 1)+1):=by
    have hd:Den 1=1:=by unfold Den; rw [den_gcd (by decide :0<(1:ℕ)),hSig1];decide
    rw [hd]
    exact one_dvd _
  exact two_modes hp hq hpq ha hb hg hGate (by decide :0<(1:ℕ)) (by decide :0<H)
    (Nat.coprime_one_left _) hC (hVQ1.trans hVQ.symm) hDiff hPay (by rw [hVQ1,add_zero];exact hFund)

#print axioms family
end ThirteenFourStock
