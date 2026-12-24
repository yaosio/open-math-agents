import RevisitBankReversible
namespace RevisitCompositeCoupling
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- A canonical row increment followed by purchase of any disjoint
part Y of its produced geometric factor, not necessarily prime.
A temporary prime whose successor pays C makes the reduced
coupled stock exchange D→E reversible. -/
theorem coupled_bank_equiv {n x Y r R D E C c k e d A:ℕ}
    (hx:x.Prime) (hr:r.Prime) (hxr:x≠r)
    (hR:0<R) (hY0:0<Y)
    (hxR:x.Coprime R) (hYr:Y.Coprime r) (hYR:Y.Coprime R)
    (hxY:x.Coprime Y) (hrR:r.Coprime R)
    (hd:0<d) (hDiv:d∣e+1)
    (hPay:x^d∣D*C) (hY:A*Y*G x d=G x (e+d+1))
    (hD:D*C*G x d=x^d*G x (e+1)) (hE:E*C=A*sig Y) (hc:r+1=C*c):
    Reach n (x^(e+d)*Y*R) (E*r*k) ↔
      Reach n (x^e*R) (D*r*k):=by
  have hG1 (p:ℕ):G p 1=1:=by simp [G]
  have hG2 (p:ℕ):G p 2=p+1:=by simp [G,Finset.sum_range_succ,add_comm]
  have hxrC:x.Coprime r:=(Nat.coprime_primes hx hr).mpr hxr
  let M:=x^e*R
  let Z:=D*r*k
  let U:=D*k*(r+1)
  let R1:=R*r
  let M1:=x^(e+d)*R1
  let W:=A*Y*k*c
  let V:=E*k*(r+1)
  let H:=x^(e+d)*Y*R
  have hM:0<M:=Nat.mul_pos (pow_pos hx.pos _) hR
  have hrC:r.Coprime M:=(hxrC.symm.pow_right _).mul_right hrR
  have hR1:0<R1:=Nat.mul_pos hR hr.pos
  have hM1:0<M1:=Nat.mul_pos (pow_pos hx.pos _) hR1
  have h1:Edge M Z (M*r) U:=by
    refine ⟨r,0,1,M,hr,by decide,hM,hrC,by simp,by simp,by simp,?_,?_⟩
    · simp only [pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
      unfold U Z;ring
  have hxC:x.Coprime R1:=hxR.mul_right hxrC
  have hMform:M*r=x^e*R1:=by unfold M R1;ring
  have hM1form:M1=(M*r)*x^d:=by
    unfold M1 M R1
    rw [pow_add];ring
  have h2:Edge (M*r) U M1 W:=by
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
  obtain ⟨j,hBank⟩:=RevisitSelfStock.self_stock Y hY0
  have hCY:M1.Coprime Y:=(hxY.pow_left _).mul_left (hYR.symm.mul_left hYr.symm) 
  have hBankIff:=RevisitBankReversible.transplant_iff (n:=n) (t:=A*k*c) hM1 hBank hCY
  have hW:W=A*k*c*Y:=by unfold W;ring
  have hV:V=A*k*c*sig Y:=by
    unfold V
    rw [hc]
    calc
      E*k*(C*c)=(E*C)*k*c:=by ring
      _=A*k*c*sig Y:=by rw [hE];ring
  have hBankForm:M1*Y=H*r:=by unfold M1 R1 H;ring
  rw [hBankForm,←hW,←hV] at hBankIff
  have hrH:r.Coprime H:=((hxrC.symm.pow_right _).mul_right hYr.symm).mul_right hrR
  have hH:0<H:=Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) hY0) hR
  have h4:Edge H (E*r*k) (H*r) V:=by
    refine ⟨r,0,1,H,hr,by decide,hH,hrH,by simp,by simp,by simp,?_,?_⟩
    · simp only [pow_one];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [show (0+1+1:ℕ)=2 by decide,show (0+1:ℕ)=1 by decide,hG1,hG2,pow_one,mul_one]
      unfold V;ring
  constructor
  · intro h
    exact Reach.down (Reach.down (hBankIff.mp (Reach.up h h4)) h2) h1
  · intro h
    exact Reach.down (hBankIff.mpr (Reach.up (Reach.up h h1) h2)) h4

#print axioms coupled_bank_equiv
end RevisitCompositeCoupling
