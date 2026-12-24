import RevisitPairMinimum
import RevisitProtectedValve
namespace RevisitTransferBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect RevisitDecision
set_option maxHeartbeats 12000000

/-- The maximum-stock one-defect state forbids a whole class
of two-step exchanges: if a paid canonical move on a different
row does not consume a factor of the cleared target's numerator,
and the new credit is divisible by its old lock, immediately
spend that entire credit. The cleared target would be clear
again at strictly larger stock. -/
theorem no_exchange {n M W p t r d g:ℕ} (hn:0<n) (h:Reach n M W)
    (ht:t.Prime) (hT:v t W=0) (hne:r≠t)
    (hg:0<g) (hgL:g∣v t M+1)
    (hGate:∀j:ℕ,G t (v t M+1)∣W*G t j↔g∣j)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p t Z→Z≤W)
    (hLegal:Legal M W r d):
    ¬((G t (v t M+1)).Coprime (D r (v r M) d)∧g∣v t (D r (v r M) d+1)):=by
  rintro ⟨hC,hCredit⟩
  obtain ⟨hM,hW,_,_,_⟩:=invariant hn h
  obtain ⟨hr,hd,hDiv,hPay⟩:=hLegal
  obtain ⟨R,hR,hRC,hForm⟩:=factor_split hM hr
  let S:=D r (v r M) d
  have hS:0<S:=by unfold S D;exact (by have hh:=RevisitPrimePowerBound.consume_lower hr hd (by omega:0<v r M+1) hDiv;have hh':0<r^(v r M+1):=pow_pos hr.pos _;omega)
  let V:=W+W/S
  have hPayr:r^d∣W:=(dvd_mul_right _ _).trans hPay
  have hLedger:=RevisitGeometricRewrite.successor_ledger hr hd hDiv hPay
  have hEq:W*G r (v r M+d+1)=V*r^d*G r (v r M+1):=by
    simpa [V,S,D,add_assoc,add_comm,add_left_comm] using hLedger
  have hReach:Reach n (M*r^d) V:=Reach.up h ⟨r,v r M,d,R,hr,hd,hR,hRC,hForm,rfl,hDiv,hPayr,hEq⟩
  have hGrow:=RevisitPaidTransition.stock_increase hr.two_le hd hW hEq
  have hV:0<V:=hW.trans hGrow
  obtain ⟨k,hK⟩:=show S∣W from hPay
  have hk:0<k:=by
    by_contra! hh
    have he:k=0:=by omega
    rw [he,mul_zero] at hK
    omega
  have hVform:V=k*(S+1):=by unfold V;rw [hK,Nat.mul_div_cancel_left _ hS];ring
  have hV0:v t k=0:=by
    have hh:=congrArg (v t) hK
    rw [hT,v_mul hS hk] at hh
    omega
  have hVcredit:v t V=v t (S+1):=by rw [hVform,v_mul hk (by omega),hV0,zero_add]
  have hSame:v t (M*r^d)=v t M:=by rw [v_mul hM (pow_pos hr.pos _),v_qpow hr,if_neg hne.symm,add_zero]
  obtain ⟨g',hg',hg'L,hGate'⟩:=RevisitLockedGate.exists_locked_gate (Z:=V) ht (by omega:0<v t M+1)
  have hGdiv:g'∣g:=RevisitProtectedValve.keep_gate hS hPay hC hGate hGate'
  have hCredit':g'∣v t V:=by rw [hVcredit];exact hGdiv.trans hCredit
  by_cases hZero:v t V=0
  · have hB:=hMax _ V hReach (Or.inr hZero)
    omega
  · have hv:0<v t V:=by omega
    have hDiv':g'∣v t (M*r^d)+1:=by rwa [hSame]
    have hGate'':∀j:ℕ,G t (v t (M*r^d)+1)∣V*G t j↔g'∣j:=by rw [hSame];exact hGate'
    obtain ⟨Y,hRY,hY,hCap,hOther⟩:=row_jump hn hReach ht hv hDiv' hGate'' hCredit' (le_rfl:v t V≤v t V)
    have hZero':v t Y=0:=by omega
    have hB:=hMax _ Y hRY (Or.inr hZero')
    omega

#print axioms no_exchange
end RevisitTransferBarrier
