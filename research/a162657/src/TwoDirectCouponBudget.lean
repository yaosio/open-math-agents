import RankThreeSaturationComplete
namespace TwoDirectCouponBudget
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Two squarefree helpers both paid directly by a single shifted
odd source (with external stock C) cannot return arbitrary credit.
Unlike a single-helper bound, both may contribute large shares. -/
theorem bound_ordered {p r s C x u w:ℕ} (hp:p.Prime) (hp3:3≤p)
    (hr:r.Prime) (hs:s.Prime) (hC:0<C) (hx:0<x) (hwu:w≤u)
    (hPay:r*s∣C*G p (x+u+w)) (hRu:p^u∣r+1) (hSw:p^w∣s+1):
    p^(u+w)≤100*C^5*p^(3*x):=by
  let X:=p^x
  let P:=p^u
  let Q:=p^w
  have hX:0<X:=pow_pos hp.pos _
  have hP:0<P:=pow_pos hp.pos _
  have hQ:0<Q:=pow_pos hp.pos _
  have hrp:r∣C*G p (x+u+w):=(dvd_mul_right r s).trans hPay
  have hRu':p^u∣G r (1+1):=by simpa [G,Finset.sum_range_succ,add_comm] using hRu
  have hOne:p^u≤4*C^3*p^(x+w):=CofundedCompanionCharge.bound hp hp3 hr hC (by omega :0<x+w) (by decide :0<(1:ℕ))
    (by simpa [pow_one,add_assoc,add_comm,add_left_comm] using hrp) hRu'
  have hOne':P≤4*C^3*X*Q:=by simpa [P,X,Q,pow_add,mul_assoc] using hOne
  have hCC:1≤C:=by omega
  by_cases hw:w=0
  · subst w
    simp only [add_zero] at hOne ⊢
    calc
      _≤4*C^3*p^x:=hOne
      _≤100*C^5*p^(3*x):=by
        rw [show 3*x=x*3 by ring,pow_mul]
        have h1:C^3≤C^5:=Nat.pow_le_pow_right hC (by decide)
        have h2:p^x≤(p^x)^3:=Nat.le_self_pow (by decide) _
        exact Nat.mul_le_mul (Nat.mul_le_mul (by decide) h1) h2
  have hw0:0<w:=by omega
  have hu0:0<u:=by omega
  have hP3:3≤P:=hp3.trans (Nat.le_self_pow hu0.ne' p)
  have hQ3:3≤Q:=hp3.trans (Nat.le_self_pow hw0.ne' p)
  have hPr:P≤r+1:=Nat.le_of_dvd (Nat.succ_pos _) hRu
  have hQs:Q≤s+1:=Nat.le_of_dvd (Nat.succ_pos _) hSw
  have hRlower:P≤2*r:=by have hh:=hr.two_le;omega
  have hSlower:Q≤2*s:=by have hh:=hs.two_le;omega
  -- A factor of four is sufficient in the stock quotient bound.
  have hProd:P*Q≤4*(r*s):=by
    have hh:=Nat.mul_le_mul hRlower hSlower
    nlinarith
  have hGeo:=G_sub_one p (x+u+w) hp.pos
  have hXP:p^(x+u+w)=X*P*Q:=by unfold X P Q;rw [←pow_add,←pow_add]
  have hDiv:r*s∣C*(X*P*Q-1):=by
    rw [←hXP,←hGeo,show C*((p-1)*G p (x+u+w))=(C*G p (x+u+w))*(p-1) by ring]
    exact dvd_mul_of_dvd_left hPay _
  let t:=C*(X*P*Q-1)/(r*s)
  have ht:t*(r*s)=C*(X*P*Q-1):=Nat.div_mul_cancel hDiv
  have htCap:t≤4*C*X:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr.pos hs.pos)
    rw [ht]
    calc
      _≤C*(X*P*Q):=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _=C*X*(P*Q):=by ring
      _≤C*X*(4*(r*s)):=Nat.mul_le_mul_left _ hProd
      _=_:=by ring
  have hRuQ:Q∣r+1:=(pow_dvd_pow p hwu).trans hRu
  -- Multiplying the congruences over the ring Z/Q, rs≡1.
  let _ : NeZero Q:=⟨hQ.ne'⟩
  have hRZ:(r:ZMod Q)=-1:=by
    have hh:((r+1:ℕ):ZMod Q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hRuQ
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hSZ:(s:ZMod Q)=-1:=by
    have hh:((s+1:ℕ):ZMod Q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hSw
    push_cast at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hTZ:((t+C:ℕ):ZMod Q)=0:=by
    have hEq:t*(r*s)+C=C*(X*P*Q):=by
      rw [ht]
      have hh:0<X*P*Q:=Nat.mul_pos (Nat.mul_pos hX hP) hQ
      calc
        _=C*(X*P*Q-1)+C*1:=by simp
        _=C*(X*P*Q-1+1):=by ring
        _=_:=by rw [show X*P*Q-1+1=X*P*Q by omega]
    have hh:=congrArg (fun n:ℕ=>(n:ZMod Q)) hEq
    push_cast at hh ⊢
    rw [hRZ,hSZ,ZMod.natCast_self] at hh
    norm_num at hh
    exact hh
  have hQDiv:Q∣t+C:=(ZMod.natCast_eq_zero_iff _ _).mp hTZ
  have hQC:Q≤5*C*X:=by
    have hh:=Nat.le_of_dvd (Nat.add_pos_right _ hC) hQDiv
    have hCX:C≤C*X:=Nat.le_mul_of_pos_right _ hX
    nlinarith
  -- Combine the one-companion difference bound with the smaller-credit bound.
  have hE:p^(u+w)=P*Q:=pow_add _ _ _
  rw [hE]
  calc
    P*Q≤(4*C^3*X*Q)*Q:=Nat.mul_le_mul_right _ hOne'
    _=4*C^3*X*(Q*Q):=by ring
    _≤4*C^3*X*((5*C*X)*(5*C*X)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul hQC hQC)
    _=100*C^5*p^(3*x):=by unfold X;rw [show 3*x=x*3 by ring,pow_mul];ring

#print axioms bound_ordered
end TwoDirectCouponBudget