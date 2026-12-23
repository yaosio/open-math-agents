import DirectSquarefreeRankBudget
import TwoDirectCouponBudget
namespace PreciseTwoDirectBudget
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 11000000

/-- Two positive squarefree direct helpers have a sharper minimum
charge bound than the general rank recurrence. -/
theorem min_two {p r s C x u w:ℕ} (hp:p.Prime) (hp5:5≤p)
    (hr:r.Prime) (hs:s.Prime) (hC:0<C) (_hx:0<x) (hwu:w≤u) (hw:0<w)
    (hPay:r*s∣C*G p (x+u+w)) (hRu:p^u∣r+1) (hSw:p^w∣s+1):
    p^w≤2*C*p^x+C:=by
  let X:=p^x
  let P:=p^u
  let Q:=p^w
  have hX:0<X:=pow_pos hp.pos _
  have hP:0<P:=pow_pos hp.pos _
  have hQ:0<Q:=pow_pos hp.pos _
  have hu:0<u:=by omega
  have hPr:P≤r+1:=Nat.le_of_dvd (Nat.succ_pos _) hRu
  have hQs:Q≤s+1:=Nat.le_of_dvd (Nat.succ_pos _) hSw
  have hP5:5≤P:=hp5.trans (Nat.le_self_pow hu.ne' p)
  have hQ5:5≤Q:=hp5.trans (Nat.le_self_pow hw.ne' p)
  have hr3:3≤r:=by omega
  have hs3:3≤s:=by omega
  have hProd:P*Q≤2*(r*s):=by
    have h1:=Nat.mul_le_mul hPr hQs
    have h2:3*r≤r*s:=by simpa [mul_comm] using Nat.mul_le_mul_left r hs3
    have h3:3*s≤r*s:=by simpa [mul_comm] using Nat.mul_le_mul_right s hr3
    nlinarith
  have hGeo:=G_sub_one p (x+u+w) hp.pos
  have hXP:p^(x+u+w)=X*P*Q:=by unfold X P Q;rw [←pow_add,←pow_add]
  have hDiv:r*s∣C*(X*P*Q-1):=by
    rw [←hXP,←hGeo,show C*((p-1)*G p (x+u+w))=(C*G p (x+u+w))*(p-1) by ring]
    exact dvd_mul_of_dvd_left hPay _
  let t:=C*(X*P*Q-1)/(r*s)
  have ht:t*(r*s)=C*(X*P*Q-1):=Nat.div_mul_cancel hDiv
  have htCap:t≤2*C*X:=by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr.pos hs.pos)
    rw [ht]
    calc
      _≤C*(X*P*Q):=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _=C*X*(P*Q):=by ring
      _≤C*X*(2*(r*s)):=Nat.mul_le_mul_left _ hProd
      _=_:=by ring
  have hRuQ:Q∣r+1:=(pow_dvd_pow p hwu).trans hRu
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
  exact (Nat.le_of_dvd (Nat.add_pos_right _ hC) hQDiv).trans (Nat.add_le_add_right htCap _)

/-- The sharp shift cap for the hard 17^8·101 case when q is
appended first and both squarefree helpers are directly funded. -/
theorem hard_shift {r s u w:ℕ} (hr:r.Prime) (hs:s.Prime) (hwu:w≤u)
    (hPay:r*s∣6*G 17 (10+u+w)) (hRu:17^u∣r+1) (hSw:17^w∣s+1):
    u+w≤32:=by
  have hp:(17:ℕ).Prime:=by decide
  have hRu':17^u∣G r 2:=by simpa [G,Finset.sum_range_succ,add_comm] using hRu
  have hRp:r^1∣6*G 17 ((10+w)+u):=by simpa [pow_one,add_assoc,add_left_comm,add_comm] using (dvd_mul_right r s).trans hPay
  have hU:=CofundedCompanionCharge.bound hp (by decide) hr (by decide :0<(6:ℕ)) (by omega :0<10+w) (by decide :0<(1:ℕ)) hRp hRu'
  have hUB:u≤12+w:=by
    by_contra! hNo
    have hH:17^(13+w)≤17^u:=Nat.pow_le_pow_right (by decide) (by omega)
    have hL:4*6^3*17^(10+w)<17^(13+w):=by
      rw [pow_add,pow_add (17:ℕ) 13]
      rw [←mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide :4*6^3*17^10<17^13) (pow_pos (by decide :0<(17:ℕ)) w)
    omega
  by_cases h0:w=0
  · omega
  have hW:=min_two hp (by decide) hr hs (by decide :0<(6:ℕ)) (by decide :0<(10:ℕ)) hwu (by omega) hPay hRu hSw
  have hWcap:w≤10:=by
    by_contra! hNo
    have hh:17^11≤17^w:=Nat.pow_le_pow_right (by decide) hNo
    have hN:2*6*17^10+6<17^11:=by decide
    omega
  omega

#print axioms min_two
#print axioms hard_shift
end PreciseTwoDirectBudget
