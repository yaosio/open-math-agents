import AdditiveFundingMenu
namespace PooledAdditiveMenu
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open AdditiveFundingMenu
set_option maxHeartbeats 13000000

/-- Two-source stock can be genuinely pooled. Source-credit
selection covers the q-length residue; common-q-credit steering
covers the p-length period AND avoids its q-return gate.
No assumption that either source pays each block individually. -/
theorem full_from_pooled_menus {p q dp dq g F0 FA FB c0:ℕ}
    (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (_hdp:0<dp) (hdq:0<dq)
    (_hg:2≤g) (hNo:¬g∣dp) (hGate:∀l:ℕ,q∣G p l↔g∣l)
    (h0:0<F0) (hA:0<FA) (hB:0<FB) (hFund:F0*FA*FB∣G p dp*G q dq)
    (W A B:Finset ℕ)
    (hWC:∀U∈W,0<U∧U.Coprime (p*q)∧Den U∣F0∧v q (sig U)=c0)
    (hAC:∀H∈A,0<H∧H.Coprime (p*q)∧Den H∣FA)
    (hBC:∀J∈B,0<J∧J.Coprime (p*q)∧Den J∣FB)
    (hWA:∀U∈W,∀H∈A,U.Coprime H) (hWB:∀U∈W,∀J∈B,U.Coprime J)
    (hAB:∀H∈A,∀J∈B,H.Coprime J)
    (hReceiver:∀z:ℕ,∃U∈W,z+v p (sig U)+1≡dp [MOD dp.lcm g])
    (hCard:dq<(A.image (fun H=>(v q (sig H):ZMod dq))).card+
      (B.image (fun J=>(v q (sig J):ZMod dq))).card):
    ∀a b:ℕ,0<a→0<b→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  classical
  let _ : NeZero dq:=⟨hdq.ne'⟩
  intro a b ha hb
  let z:ZMod dq:=-(b+c0+1:ℕ)
  obtain ⟨u,hu,vv,hvv,hSum⟩:=two_sumsets hdq _ _ hCard z
  obtain ⟨H,hH,huE⟩:=Finset.mem_image.mp hu
  obtain ⟨J,hJ,hvE⟩:=Finset.mem_image.mp hvv
  rw [←huE,←hvE] at hSum
  obtain ⟨hH0,hHC,hHP⟩:=hAC H hH
  obtain ⟨hJ0,hJC,hJP⟩:=hBC J hJ
  have hHJ:=hAB H hH J hJ
  let R:=H*J
  have hR:0<R:=Nat.mul_pos hH0 hJ0
  have hRC:R.Coprime (p*q):=hHC.mul_left hJC
  have hRS:sig R=sig H*sig J:=sigmul hHJ
  have hRP:Den R∣FA*FB:=paid_mul hA hB hH0 hJ0 hHJ hHP hJP
  let y:=b+c0+v q (sig R)
  have hZero:((y+1:ℕ):ZMod dq)=0:=by
    unfold y
    rw [hRS,v_mul (sig_pos hH0) (sig_pos hJ0)]
    push_cast
    have hz:z=-(b+c0+1:ℕ):=rfl
    rw [hz] at hSum
    push_cast at hSum
    linear_combination hSum
  have hDQ:dq∣y+1:=(ZMod.natCast_eq_zero_iff _ _).mp hZero
  let base:=a+v p (G q (y+1))+v p (sig R)
  obtain ⟨U,hU,hMod⟩:=hReceiver base
  obtain ⟨hU0,hUC,hUP,hUQ⟩:=hWC U hU
  have hUR:U.Coprime R:=(hWA U hU H hH).mul_right (hWB U hU J hJ)
  let K:=U*R
  let x:=base+v p (sig U)
  have hDP:dp∣x+1:=by
    have h:=hMod.of_dvd (Nat.dvd_lcm_left dp g)
    change x+1≡dp [MOD dp] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hQuiet:¬q∣G p (x+1):=by
    intro h
    have hX:g∣x+1:=(hGate _).mp h
    have h:=hMod.of_dvd (Nat.dvd_lcm_right dp g)
    change x+1≡dp [MOD g] at h
    exact hNo (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hX)))
  have hK:0<K:=Nat.mul_pos hU0 hR
  have hKC:K.Coprime (p*q):=hUC.mul_left hRC
  have hKS:sig K=sig U*sig R:=sigmul hUR
  have hKP:Den K∣F0*FA*FB:=by simpa [K,R,mul_assoc] using paid_mul h0 (Nat.mul_pos hA hB) hU0 hR hUR hUP hRP
  have hFull:F0*FA*FB∣G p (x+1)*G q (y+1):=hFund.trans (Nat.mul_dvd_mul
    (by obtain ⟨k,hk⟩:=hDP;rw [hk];exact period_funding (dvd_refl _))
    (by obtain ⟨k,hk⟩:=hDQ;rw [hk];exact period_funding (dvd_refl _)))
  have hV:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd hQuiet
  refine ⟨p^x*q^y*K,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hK,?_⟩
  exact (PairFundedModes.funded_ledger hp hq hpq ha hb hK hKC).mpr
    ⟨by rw [hKS,v_mul (sig_pos hU0) (sig_pos hR)];unfold x base;omega,
    by rw [hV,hKS,v_mul (sig_pos hU0) (sig_pos hR),hUQ];unfold y;omega,hKP.trans hFull⟩
#print axioms full_from_pooled_menus
end PooledAdditiveMenu
