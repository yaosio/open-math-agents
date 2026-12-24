import RevisitSelfStock
namespace RevisitBankReversible
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000
/-- A disjoint paid monotone bank may be both installed and
uninstalled by reversible canonical moves. -/
theorem transplant_iff {B F V k:ℕ} {n M t:ℕ}
    (hM:0<M) (h:RevisitCanonicalWalk.Walk true F B V k)
    (hC:M.Coprime B):
    Reach n (M*B) (t*V) ↔ Reach n M (t*F):=by
  induction h with
  | start=>simp
  | @step m Z k p e d R W h hp hd hR hCR hm hPay hEq hDiv ih=>
    have hMC:M.Coprime m:=hC.of_dvd_right (dvd_mul_right _ _)
    have hMP:M.Coprime p:=hC.of_dvd_right ((dvd_pow_self _ hd.ne').trans (dvd_mul_left _ _))

    have hOther:p.Coprime (M*R):=hMP.symm.mul_right hCR
    have hMForm:M*m=p^e*(M*R):=by rw [hm];ring
    have hStock:p^d∣t*Z:=hPay.trans (dvd_mul_left _ _)
    have hEq':(t*Z)*G p (e+d+1)=(t*W)*p^d*G p (e+1):=by
      calc
        _=t*(Z*G p (e+d+1)):=by ring
        _=t*(W*p^d*G p (e+1)):=by rw [hEq]
        _=_:=by ring
    have he:Edge (M*m) (t*Z) (M*(m*p^d)) (t*W):=
      ⟨p,e,d,M*R,hp,hd,Nat.mul_pos hM hR,hOther,hMForm,by ring,hDiv rfl,hStock,hEq'⟩
    exact ⟨fun hNew=>(ih hMC).mp (Reach.down hNew he),fun hOld=>Reach.up ((ih hMC).mpr hOld) he⟩


#print axioms transplant_iff
end RevisitBankReversible
