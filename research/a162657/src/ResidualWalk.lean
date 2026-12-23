import ResidualPoweredCoupon
namespace ResidualWalk
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 9000000

/-- Any disjoint odd powered block is allowed as a walk step if its
minimal debt fits the actual residual and its q-credit is at most
one. Each step contributes at least one binary unit. -/
inductive Walk (p q F:ℕ):ℕ→ℕ→Prop
  | base : Walk p q F 0 1
  | step {N R H:ℕ} (hW:Walk p q F N R)
      (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2) (hRH:R.Coprime H)
      (hPay:Den H∣(F*sig R)/R) (hQ:v q (sig H)≤1) (hEven:2∣sig H):
      Walk p q F (N+1) (R*H)

theorem invariant {p q F N R:ℕ} (hF:0<F) (hW:Walk p q F N R):
    0<R∧R.Coprime (p*q)∧R.Coprime 2∧Den R∣F∧2^N∣sig R∧v q (sig R)≤N:=by
  induction hW with
  | base =>
    have hSig:sig 1=1:=by simp [sig]
    have hV:v q (sig 1)=0:=by rw [hSig];simp [v]
    have hD:Den 1∣F:=(ResidualPoweredCoupon.paid_iff (by decide :0<1) hF).mpr (one_dvd _)
    exact ⟨by decide,Nat.coprime_one_left _,Nat.coprime_one_left _,hD,by simp,hV.le⟩
  | @step N R H hW hH hHC hH2 hRH hPay hQ hEven ih =>
    obtain ⟨hR,hRC,hR2,hRP,hRB,hRQ⟩:=ih
    have hRP':Den (R*H)∣F:=(ResidualPoweredCoupon.append_iff hF hR hH hRH hRP).mpr hPay
    have hSig:sig (R*H)=sig R*sig H:=sigmul hRH
    refine ⟨Nat.mul_pos hR hH,hRC.mul_left hHC,hR2.mul_left hH2,hRP',?_,?_⟩
    · rw [hSig,pow_succ]
      exact Nat.mul_dvd_mul hRB hEven
    · rw [hSig,v_mul (sig_pos hR) (sig_pos hH)]
      omega

/-- Every intermediate integer q-credit up to the final one can be
realized by a walk_prefix. Thus using descendants never loses our exact
adaptive control of q-credit. -/
theorem walk_prefix {p q F N R k:ℕ} (hF:0<F) (hW:Walk p q F N R) (hk:k≤v q (sig R)):
    ∃M P:ℕ,M≤N∧Walk p q F M P∧v q (sig P)=k:=by
  induction hW with
  | base =>
    have hSig:sig 1=1:=by simp [sig]
    have hV:v q (sig 1)=0:=by rw [hSig];simp [v]
    exact ⟨0,1,le_rfl,Walk.base,by omega⟩
  | @step N R H hW hH hHC hH2 hRH hPay hQ hEven ih =>
    have hR:0<R:=(invariant hF hW).1
    have hSig:sig (R*H)=sig R*sig H:=sigmul hRH
    have hSum:v q (sig (R*H))=v q (sig R)+v q (sig H):=by rw [hSig,v_mul (sig_pos hR) (sig_pos hH)]
    by_cases h:k≤v q (sig R)
    · obtain ⟨M,P,hM,hP,hPQ⟩:=ih h
      exact ⟨M,P,by omega,hP,hPQ⟩
    · exact ⟨N+1,R*H,le_rfl,Walk.step hW hH hHC hH2 hRH hPay hQ hEven,by omega⟩
theorem two_rows_paid {p q a b S U R g:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hS:0<S) (hU:0<U) (_hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hSame:v q (G 2 S)=v q (G 2 U)) (hDiff:v p (G 2 S)%g≠v p (G 2 U)%g)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hR2:R.Coprime 2)
    (hPay:Den R∣G q (b+v q (G 2 S)+v q (sig R)+1))
    (hRes:2^(max S U-1)∣sig R):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let B:=b+v q (G 2 S)+v q (sig R)+1
  let X:=a+v p (G q B)+v p (sig R)+1
  have hResS:= (pow_dvd_pow 2 (show S-1≤max S U-1 by have h:=le_max_left S U;omega)).trans hRes
  have hResU:= (pow_dvd_pow 2 (show U-1≤max S U-1 by have h:=le_max_right S U;omega)).trans hRes
  by_cases hBad:g∣a+v p (G q B)+v p (sig R)+v p (G 2 S)+1
  · have hGood:¬g∣a+v p (G q B)+v p (sig R)+v p (G 2 U)+1:=by
      intro h2
      have h1:g∣X+v p (G 2 S):=by unfold X;rw [show a+v p (G q B)+v p (sig R)+1+v p (G 2 S)=a+v p (G q B)+v p (sig R)+v p (G 2 S)+1 by omega]; exact hBad
      have h2':g∣X+v p (G 2 U):=by unfold X;rw [show a+v p (G q B)+v p (sig R)+1+v p (G 2 U)=a+v p (G q B)+v p (sig R)+v p (G 2 U)+1 by omega];exact h2
      exact hDiff (Nat.ModEq.add_left_cancel' X ((Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2').symm))
    exact ResidualPoweredCoupon.single_paid hp hq hpq hp3 ha hb hU hR hRC hR2 (by rwa [←hSame]) hResU
      (by rw [←hSame];exact fun h=>hGood ((hGate _).mp h))
  · exact ResidualPoweredCoupon.single_paid hp hq hpq hp3 ha hb hS hR hRC hR2 hPay hResS
      (fun h=>hBad ((hGate _).mp h))

/-- The adaptive menu applies to paid descendant walks as well as to
direct root sets. A walk may start from a single rough cyclotomic root,
consume its numerator, and continue into new funded blocks. -/
theorem walk_menu {p q a b T U K g N R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hU:0<U) (hTQ:q∣G 2 T) (hUQ:q∣G 2 U)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l) (hSame:v q (G 2 T)=v q (G 2 U))
    (hDiff:v p (G 2 T)%g≠v p (G 2 U)%g) (hK:max T U-1≤K)
    (hW:Walk p q (G q (b+v q (G 2 T)+K+1)) N R)
    (hSize:max T U*q^(K-v q (sig R))-1≤N):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let F:=G q (b+v q (G 2 T)+K+1)
  have hF:0<F:=Gpos _ _ (by omega)
  by_cases hc:K≤v q (sig R)
  · obtain ⟨M,P,hM,hP,hPQ⟩:=walk_prefix hF hW hc
    obtain ⟨hP0,hPC,hP2,hPP,hPB,hPN⟩:=invariant hF hP
    have hM':K≤M:=by omega
    exact two_rows_paid hp hq hpq hp3 ha hb hT hU hg hGate hSame hDiff hP0 hPC hP2
      (by rwa [hPQ]) ((pow_dvd_pow 2 (by omega :max T U-1≤M)).trans hPB)
  · let i:=K-v q (sig R)
    let S:=T*q^i
    let S':=U*q^i
    have hS:0<S:=Nat.mul_pos hT (pow_pos hq.pos _)
    have hS':0<S':=Nat.mul_pos hU (pow_pos hq.pos _)
    obtain ⟨hR,hRC,hR2,hRP,hRB,hRN⟩:=invariant hF hW
    obtain ⟨hVS,hVS',hVP,hVP'⟩:=AdaptiveBinaryMenu.menu_steps hp hq hpq hp3 hT hU hTQ hUQ hSame i
    have hSize':max S S'-1≤N:=by
      have hM:max S S'≤max T U*q^i:=max_le (Nat.mul_le_mul_right _ (le_max_left _ _)) (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact (Nat.sub_le_sub_right hM _).trans hSize
    have hEq:b+v q (G 2 S)+v q (sig R)+1=b+v q (G 2 T)+K+1:=by
      change b+v q (G 2 (T*q^i))+v q (sig R)+1=_
      rw [hVS]
      unfold i
      omega
    exact two_rows_paid hp hq hpq hp3 ha hb hS hS' hg hGate (hVS.trans hVS'.symm)
      (by rw [show S=T*q^i from rfl,show S'=U*q^i from rfl,hVP,hVP'];exact hDiff)
      hR hRC hR2 (by rwa [hEq]) ((pow_dvd_pow 2 hSize').trans hRB)
#print axioms invariant
#print axioms walk_prefix
#print axioms two_rows_paid
#print axioms walk_menu
end ResidualWalk
