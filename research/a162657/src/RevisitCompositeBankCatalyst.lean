import RevisitBankReversible
namespace RevisitCompositeBankCatalyst
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- A canonical row increment followed by purchase of any disjoint
part Y of its produced geometric factor, not necessarily prime.
Any disjoint paid bank with output divisible by C makes the reduced
coupled stock exchange D→E reversible. -/
theorem coupled_bank_catalyst {n x Y H F V R D E C c k e d A j:ℕ}
    (hx:x.Prime) (hH:0<H)
    (hBank:RevisitCanonicalWalk.Walk true F H V j)
    (hR:0<R) (hY0:0<Y)
    (hxR:x.Coprime R) (hYH:Y.Coprime H) (hYR:Y.Coprime R)
    (hxY:x.Coprime Y) (hxH:x.Coprime H) (hHR:H.Coprime R)
    (hd:0<d) (hDiv:d∣e+1)
    (hPay:x^d∣D*C) (hY:A*Y*G x d=G x (e+d+1))
    (hD:D*C*G x d=x^d*G x (e+1)) (hE:E*C=A*sig Y) (hc:V=C*c):
    Reach n (x^(e+d)*Y*R) (E*F*k) ↔
      Reach n (x^e*R) (D*F*k):=by
  let M:=x^e*R
  let Z:=D*F*k
  let U:=D*k*V
  let R1:=R*H
  let M1:=x^(e+d)*R1
  let W:=A*Y*k*c
  let V1:=E*k*V
  let N:=x^(e+d)*Y*R
  have hM:0<M:=Nat.mul_pos (pow_pos hx.pos _) hR
  have hMC:M.Coprime H:=(hxH.pow_left _).mul_left hHR.symm
  have hR1:0<R1:=Nat.mul_pos hR hH
  have hM1:0<M1:=Nat.mul_pos (pow_pos hx.pos _) hR1
  have h1:=RevisitBankReversible.transplant_iff (n:=n) (t:=D*k) hM hBank hMC
  have hF: D*k*F=Z:=by unfold Z;ring
  rw [hF] at h1
  have hxC:x.Coprime R1:=hxR.mul_right hxH
  have hMform:M*H=x^e*R1:=by unfold M R1;ring
  have hM1form:M1=(M*H)*x^d:=by
    unfold M1 M R1
    rw [pow_add];ring
  have h2:Edge (M*H) U M1 W:=by
    refine ⟨x,e,d,R1,hx,hd,hR1,hxC,hMform,hM1form,hDiv,?_,?_⟩
    · have hh:U=D*C*k*c:=by unfold U;rw [hc];ring
      rw [hh]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hPay k) c
    · rw [←hY]
      unfold U W
      rw [hc]
      calc
        _=(D*C*G x d)*k*c*(A*Y):=by ring
        _=x^d*G x (e+1)*k*c*(A*Y):=by rw [hD]
        _=_:=by ring
  obtain ⟨j1,hSB⟩:=RevisitSelfStock.self_stock Y hY0
  have hCY:M1.Coprime Y:=(hxY.pow_left _).mul_left (hYR.symm.mul_left hYH.symm) 
  have hBankIff:=RevisitBankReversible.transplant_iff (n:=n) (t:=A*k*c) hM1 hSB hCY
  have hW:W=A*k*c*Y:=by unfold W;ring
  have hV:V1=A*k*c*sig Y:=by
    unfold V1
    rw [hc]
    calc
      E*k*(C*c)=(E*C)*k*c:=by ring
      _=A*k*c*sig Y:=by rw [hE];ring
  have hBankForm:M1*Y=N*H:=by unfold M1 R1 N;ring
  rw [hBankForm,←hW,←hV] at hBankIff
  have hNC:N.Coprime H:=((hxH.pow_left _).mul_left hYH).mul_left hHR.symm
  have hN:0<N:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hY0) hR
  have h4:=RevisitBankReversible.transplant_iff (n:=n) (t:=E*k) hN hBank hNC
  have hF':E*k*F=E*F*k:=by ring
  rw [hF'] at h4
  constructor
  · intro h
    exact h1.mp (Reach.down (hBankIff.mp (h4.mpr h)) h2)
  · intro h
    exact h4.mp (hBankIff.mpr (Reach.up (h1.mpr h) h2))

#print axioms coupled_bank_catalyst
end RevisitCompositeBankCatalyst
