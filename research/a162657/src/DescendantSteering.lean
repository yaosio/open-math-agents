import ResidualWalk
namespace DescendantSteering
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 8000000

/-- Two q-neutral blocks with different receiver-credit residues,
funded in one source period, solve every a for source b in that
period. No binary row at all. The blocks may contain powered
descendants and may internally fund themselves. -/
theorem zero_binary_period {p q d g R H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hR:0<R) (hH:0<H) (hRC:R.Coprime (p*q)) (hHC:H.Coprime (p*q))
    (hR2:R.Coprime 2) (hH2:H.Coprime 2)
    (hRP:Den R∣G q d) (hHP:Den H∣G q d)
    (hRQ:v q (sig R)=0) (hHQ:v q (sig H)=0)
    (hDiff:v p (sig R)%g≠v p (sig H)%g):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro a b ha hb hD
  have hF:G q d∣G q (b+1):=by obtain ⟨k,hk⟩:=hD;rw [hk];exact period_funding (dvd_refl _)
  have hG:G 2 1=1:=by simp [G]
  have hZ:v q (G 2 1)=0:=by rw [hG];simp [v]
  exact ResidualPoweredCoupon.choice_paid hp hq hpq hp3 ha hb (by decide :0<1) hg hGate hR hH
    hRC hHC hR2 hH2 (by simpa [hZ] using hRP.trans hF) (by simpa [hZ] using hHP.trans hF)
    hRQ hHQ (by simp) (by simp) hDiff

/-- A root r of the source stock can finance a descendant s through
r+1; s need not divide the source geometric sum. Its p-credit can
give the two choices even if the original stock has no p-credit. -/
theorem two_level_period {p q d g r s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hd:0<d) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hr:r.Prime) (hs:s.Prime) (hr2:r≠2) (hs2:s≠2) (hrp:r≠p) (hsp:s≠p)
    (hrq:r≠q) (hsq:s≠q) (hrs:r≠s)
    (hrPay:r∣G q d) (hsPay:s∣r+1) (hrQ:v q (r+1)=0) (hsQ:v q (s+1)=0)
    (hsP:¬g∣v p (s+1)):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G q d:=Gpos _ _ hd
  have hRC:=RootPairCoupon.root_coprime hp hq hr hrp hrq
  have hSC:=RootPairCoupon.root_coprime hp hq hs hsp hsq
  have hR2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hS2:s.Coprime 2:=(Nat.coprime_primes hs Nat.prime_two).mpr hs2
  have hC:r.Coprime s:=(Nat.coprime_primes hr hs).mpr hrs
  have hRP:Den r∣G q d:=(ResidualPoweredCoupon.paid_iff hr.pos hF).mpr (dvd_mul_of_dvd_left hrPay _)
  have hSig:sig (r*s)=sig r*sig s:=sigmul hC
  have hPaid:r*s∣G q d*sig (r*s):=by
    rw [hSig,←mul_assoc]
    have hS:s∣sig r:=by rw [sigprime hr];exact hsPay
    exact (Nat.mul_dvd_mul hrPay hS).trans (dvd_mul_right _ _)
  have hHP:Den (r*s)∣G q d:=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hr.pos hs.pos) hF).mpr hPaid
  have hRQ:v q (sig r)=0:=by rwa [sigprime hr]
  have hSQ:v q (sig s)=0:=by rwa [sigprime hs]
  have hHQ:v q (sig (r*s))=0:=by rw [hSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos),hRQ,hSQ,zero_add]
  have hDiff:v p (sig r)%g≠v p (sig (r*s))%g:=by
    intro h
    rw [hSig,v_mul (sig_pos hr.pos) (sig_pos hs.pos),sigprime hs] at h
    have he:Nat.ModEq g (v p (sig r)+0) (v p (sig r)+v p (s+1)):=by simpa [Nat.ModEq] using h
    exact hsP (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (v p (sig r)) he).symm)
  exact zero_binary_period hp hq hpq hp3 hg hGate hr.pos (Nat.mul_pos hr.pos hs.pos)
    hRC (hRC.mul_left hSC) hR2 (hR2.mul_left hS2) hRP hHP hRQ hHQ hDiff

/-- A single root r may have zero receiver credit, yet any funded
powered descendant H produces the steering residue; this version
does not restrict the descendant to squarefree or to a single prime. -/
theorem powered_descendant_period {p q d g r H:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hd:0<d) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q)
    (hrPay:r∣G q d) (hrQ:v q (r+1)=0)
    (hH:0<H) (hHC:H.Coprime (p*q)) (hH2:H.Coprime 2) (hRH:r.Coprime H)
    (hPay:Den H∣r+1) (hHQ:v q (sig H)=0) (hHP:¬g∣v p (sig H)):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  have hF:0<G q d:=Gpos _ _ hd
  have hRC:=RootPairCoupon.root_coprime hp hq hr hrp hrq
  have hR2:r.Coprime 2:=(Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hRP:Den r∣G q d:=(ResidualPoweredCoupon.paid_iff hr.pos hF).mpr (dvd_mul_of_dvd_left hrPay _)
  have hSig:sig (r*H)=sig r*sig H:=sigmul hRH
  have hHpaid:H∣(r+1)*sig H:=(ResidualPoweredCoupon.paid_iff hH (Nat.succ_pos r)).mp hPay
  have hPaid:r*H∣G q d*sig (r*H):=by
    rw [hSig,sigprime hr]
    exact Nat.mul_dvd_mul hrPay hHpaid
  have hRHP:Den (r*H)∣G q d:=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hr.pos hH) hF).mpr hPaid
  have hRQ:v q (sig r)=0:=by rwa [sigprime hr]
  have hRHQ:v q (sig (r*H))=0:=by rw [hSig,v_mul (sig_pos hr.pos) (sig_pos hH),hRQ,hHQ,zero_add]
  have hDiff:v p (sig r)%g≠v p (sig (r*H))%g:=by
    intro h
    rw [hSig,v_mul (sig_pos hr.pos) (sig_pos hH)] at h
    have he:Nat.ModEq g (v p (sig r)+0) (v p (sig r)+v p (sig H)):=by simpa [Nat.ModEq] using h
    exact hHP (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (v p (sig r)) he).symm)
  exact zero_binary_period hp hq hpq hp3 hg hGate hr.pos (Nat.mul_pos hr.pos hH)
    hRC (hRC.mul_left hHC) hR2 (hR2.mul_left hH2) hRP hRHP hRQ hRHQ hDiff

/-- Any paid descendant walk ending q-neutral and with a nonzero
receiver-credit residue proves an entire source progression, even if
only one initial root was available and every intermediate root was
neutral at both targets. No binary correction is needed. -/
theorem walk_period {p q d g N R:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hd:0<d) (hg:2≤g) (hGate:∀l,q∣G p l↔g∣l)
    (hW:ResidualWalk.Walk p q (G q d) N R)
    (hQ:v q (sig R)=0) (hP:¬g∣v p (sig R)):
    ∀a b:ℕ,0<a→0<b→d∣b+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨hR,hRC,hR2,hRP,_,_⟩:=ResidualWalk.invariant (Gpos q d hd) hW
  have hSig:sig 1=1:=by simp [sig]
  have hVQ:v q (sig 1)=0:=by rw [hSig];simp [v]
  have hVP:v p (sig 1)=0:=by rw [hSig];simp [v]
  have hD:Den 1∣G q d:=(ResidualPoweredCoupon.paid_iff (by decide :0<1) (Gpos q d hd)).mpr (one_dvd _)
  exact zero_binary_period hp hq hpq hp3 hg hGate (by decide :0<1) hR
    (Nat.coprime_one_left _) hRC (Nat.coprime_one_left _) hR2 hD hRP hVQ hQ
    (by rw [hVP,Nat.zero_mod];exact fun hh=>hP (Nat.dvd_of_mod_eq_zero hh.symm))
#print axioms walk_period
#print axioms zero_binary_period
#print axioms two_level_period
#print axioms powered_descendant_period
end DescendantSteering
