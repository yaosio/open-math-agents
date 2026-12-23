import SmallStock17101
namespace AdditiveFundingMenu
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open UniformPoweredDescendantSteering
set_option maxHeartbeats 12000000

/-- Two menus whose cardinalities sum to more than the period
cover the whole residue group. No primality condition on the
period is required. -/
theorem two_sumsets {d:ℕ} (hd:0<d) (A B:Finset (ZMod d))
    (hCard:d<A.card+B.card) (z:ZMod d):
    ∃x∈A,∃y∈B,x+y=z:=by
  classical
  let _ : NeZero d:=⟨hd.ne'⟩
  let f:ZMod d ↪ ZMod d:=⟨fun y=>z-y,by intro x y h; exact sub_right_injective h⟩
  let C:=B.map f
  have hC:C.card=B.card:=Finset.card_map _
  by_contra hn
  push Not at hn
  have hDis:Disjoint A C:=by
    apply Finset.disjoint_left.mpr
    intro x hx hxC
    obtain ⟨y,hy,hEq⟩:=Finset.mem_map.mp hxC
    have he:z-y=x:=hEq
    exact hn x hx y hy (by rw [←he];abel)
  have hUnion:(A∪C).card=A.card+C.card:=Finset.card_union_of_disjoint hDis
  have hBound:(A∪C).card≤d:=by
    have hh:=Finset.card_le_univ (A∪C)
    simpa [ZMod.card] using hh
  omega

theorem paid_mul {F G H J:ℕ} (hF:0<F) (hG:0<G) (hH:0<H) (hJ:0<J)
    (hC:H.Coprime J) (hPH:Den H∣F) (hPJ:Den J∣G):Den (H*J)∣F*G:=by
  have hD: H*J∣(F*sig H)*(G*sig J):=Nat.mul_dvd_mul
    ((ResidualPoweredCoupon.paid_iff hH hF).mp hPH) ((ResidualPoweredCoupon.paid_iff hJ hG).mp hPJ)
  apply (ResidualPoweredCoupon.paid_iff (Nat.mul_pos hH hJ) (Nat.mul_pos hF hG)).mpr
  rw [sigmul hC]
  convert hD using 1; ring

/-- Independent funded block menus can cover every source residue,
even with large and non-unit charges. A separate pair of steering
modes absorbs the receiver conflict. This is a conditional uniform
construction for both exponents rather than another fixed-pair grid. -/
theorem full_from_two_menus {p q d F0 FA FB U V:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hd:0<d) (h0:0<F0) (hA:0<FA) (hB:0<FB)
    (hFund:F0*FA*FB∣G q d)
    (hU:0<U) (hV:0<V) (hUC:U.Coprime (p*q)) (hVC:V.Coprime (p*q))
    (hUP:Den U∣F0) (hVP:Den V∣F0)
    (hQ:v q (sig U)=v q (sig V)) (hP:v p (sig V)=v p (sig U)+1)
    (A B:Finset ℕ)
    (hAC:∀H∈A,0<H∧H.Coprime (p*q)∧U.Coprime H∧V.Coprime H∧Den H∣FA)
    (hBC:∀H∈B,0<H∧H.Coprime (p*q)∧U.Coprime H∧V.Coprime H∧Den H∣FB)
    (hAB:∀H∈A,∀J∈B,H.Coprime J)
    (hCard:d<(A.image (fun H=>(v q (sig H):ZMod d))).card+(B.image (fun J=>(v q (sig J):ZMod d))).card):
    ∀a b:ℕ,0<a→0<b→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let _ : NeZero d:=⟨hd.ne'⟩
  intro a b ha hb
  let z:ZMod d:=-(b+v q (sig U)+1:ℕ)
  obtain ⟨x,hx,y,hy,hSum⟩:=two_sumsets hd _ _ hCard z
  obtain ⟨H,hH,hxE⟩:=Finset.mem_image.mp hx
  obtain ⟨J,hJ,hyE⟩:=Finset.mem_image.mp hy
  rw [←hxE,←hyE] at hSum
  obtain ⟨hH0,hHC,hUH,hVH,hHP⟩:=hAC H hH
  obtain ⟨hJ0,hJC,hUJ,hVJ,hJP⟩:=hBC J hJ
  have hHJ:=hAB H hH J hJ
  let R:=H*J
  have hR:0<R:=Nat.mul_pos hH0 hJ0
  have hRC:R.Coprime (p*q):=hHC.mul_left hJC
  have hUR:U.Coprime R:=hUH.mul_right hUJ
  have hVR:V.Coprime R:=hVH.mul_right hVJ
  have hRP:Den R∣FA*FB:=paid_mul hA hB hH0 hJ0 hHJ hHP hJP
  have hRS:sig R=sig H*sig J:=sigmul hHJ
  let X:=U*R
  let Y:=V*R
  have hX:0<X:=Nat.mul_pos hU hR
  have hY:0<Y:=Nat.mul_pos hV hR
  have hXC:X.Coprime (p*q):=hUC.mul_left hRC
  have hYC:Y.Coprime (p*q):=hVC.mul_left hRC
  have hXS:sig X=sig U*sig R:=sigmul hUR
  have hYS:sig Y=sig V*sig R:=sigmul hVR
  have hSame:v q (sig X)=v q (sig Y):=by rw [hXS,hYS,v_mul (sig_pos hU) (sig_pos hR),v_mul (sig_pos hV) (sig_pos hR),hQ]
  have hStep:v p (sig Y)=v p (sig X)+1:=by rw [hXS,hYS,v_mul (sig_pos hU) (sig_pos hR),v_mul (sig_pos hV) (sig_pos hR),hP];omega
  have hC:v q (sig X)=v q (sig U)+v q (sig H)+v q (sig J):=by rw [hXS,hRS,v_mul (sig_pos hU) (Nat.mul_pos (sig_pos hH0) (sig_pos hJ0)),v_mul (sig_pos hH0) (sig_pos hJ0)];omega
  have hZero:((b+v q (sig X)+1:ℕ):ZMod d)=0:=by
    rw [hC]
    push_cast
    change (v q (sig H):ZMod d)+(v q (sig J):ZMod d)=z at hSum
    have hz:z=-(b+v q (sig U)+1:ℕ):=rfl
    rw [hz] at hSum
    push_cast at hSum
    linear_combination hSum
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hDiff:v p (sig X)%g≠v p (sig Y)%g:=by rw [hStep];exact AdaptiveBinaryMenu.succ_residue_ne hg
  have hXP:Den X∣F0*FA*FB:=by simpa [X,R,mul_assoc] using paid_mul h0 (Nat.mul_pos hA hB) hU hR hUR hUP hRP
  have hYP:Den Y∣F0*FA*FB:=by simpa [Y,R,mul_assoc] using paid_mul h0 (Nat.mul_pos hA hB) hV hR hVR hVP hRP
  have hPeriod:d∣b+v q (sig X)+1:=(ZMod.natCast_eq_zero_iff _ _).mp hZero
  have hF:F0*FA*FB∣G q (b+v q (sig X)+1):=hFund.trans (by obtain ⟨k,hk⟩:=hPeriod;rw [hk];exact period_funding (dvd_refl _))
  exact two_modes hp hq hpq ha hb hg hGate hX hY hXC hYC hSame hDiff (hXP.trans hF) (hYP.trans hF)

#print axioms full_from_two_menus
end AdditiveFundingMenu
