import ProbabilisticDescending
namespace DensityOneLedger
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 7000000

/-- Positive bounded shift implementing an arbitrary return-cover
modulus without a search over individual exponent values. -/
theorem shift_to_multiple {Q:ℕ} (hQ:0<Q) (x:ℕ):
    ∃j:ℕ,0<j ∧ j≤Q ∧ Q∣x+j := by
  let j:=Q-x%Q
  have hmod:=Nat.mod_lt x hQ
  refine ⟨j,by unfold j;omega,by unfold j;omega,?_⟩
  refine ⟨x/Q+1,?_⟩
  unfold j
  rw [Nat.mul_add,Nat.mul_one]
  have hh:=Nat.mod_add_div x Q
  omega

/-- Return gates sharing any prime with the chosen modulus are
automatically silent at an exponent shifted to a multiple of it. -/
theorem gate_silent {p q d Q e r:ℕ} (hr:r.Prime) (hrQ:r∣Q)
    (hrd:r∣d) (hQ:Q∣e) (hGate:∀l:ℕ,q∣G p l ↔ d∣l):
    ¬q∣G p (e+1) := by
  intro h
  have h1:r∣e+1:=hrd.trans ((hGate _).mp h)
  exact hr.not_dvd_one (by
    have h2:=Nat.dvd_sub h1 (hrQ.trans hQ)
    simpa using h2)

/-- First close a descending medium-prime vector, then use a fully
paid fixed-menu helper to close the protected small-prime vector.
All interference conditions are explicit and no helper denominator
survives. -/
theorem two_stage {P S:Finset ℕ} (hP:PrimeSet P) (hS:PrimeSet S)
    {u:ℕ} (hu:0<u) (huS:∀p∈S,u.Coprime p)
    (a e:ℕ→ℕ)
    (hE:∀p∈S,e p=a p+v p (sig u)+∑q∈S.filter (fun q=>p<q),v p (G q (e q+1)))
    (hNo:∀p∈S,∀q∈S,p<q→¬q∣G p (e p+1))
    (hSafe:u.Coprime (sig (PowProd S e)))
    {r:ℕ} (hr:r.Prime) (hrP:r∉P)
    (hVr:(u*PowProd S e).Coprime r)
    (hVP:∀p∈P,(u*PowProd S e).Coprime p)
    (hPay:r∣sig u)
    (b f:ℕ→ℕ)
    (hf:∀p∈P,f p=b p+v p (sig (u*PowProd S e))+v p (r+1))
    (hOld:∀p,0<v p (Den u*PowProd S a)→v p (r+1)=0)
    (hQuiet:∀p,p∈P ∨ 0<v p (Den u*PowProd S a)→v p (sig (PowProd P f))=0) :
    0<u*PowProd S e*r*PowProd P f ∧
      Den (u*PowProd S e*r*PowProd P f)=Den u*PowProd S a*PowProd P b := by
  let V:=u*PowProd S e
  have hR:0<PowProd S e:=pow_prod_pos hS _
  have huR:u.Coprime (PowProd S e):=by
    unfold PowProd
    exact Nat.Coprime.prod_right (fun p hp=>(huS p hp).pow_right _)
  obtain ⟨hV,hD⟩:=ProbabilisticDescending.close hS hu huS a e hE hNo hSafe
  have hFund:r^1∣sig V:=by
    unfold V
    rw [pow_one,sigmul huR]
    exact hPay.trans (dvd_mul_right _ _)
  have hF:∀p∈P,f p=b p+v p (sig V)+v p (sig (r^1)):=by
    intro p hp
    rw [pow_one,sigprime hr]
    exact hf p hp
  have hO:∀p,0<v p (Den V)→v p (sig (r^1))=0:=by
    intro p hp
    rw [pow_one,sigprime hr]
    apply hOld p
    exact hD ▸ hp
  have hQ:∀p,p∈P ∨ 0<v p (Den V)→v p (sig (PowProd P f))=0:=by
    intro p hp
    apply hQuiet p
    exact hD ▸ hp
  obtain ⟨hw,hW⟩:=OneCarrierCore.funded_product hP hV hr hrP hVr hVP hFund b f hF hO hQ
  rw [hD,pow_one] at hW
  rw [pow_one] at hw
  exact ⟨hw,hW⟩

#print axioms shift_to_multiple
#print axioms gate_silent
#print axioms two_stage
end DensityOneLedger
