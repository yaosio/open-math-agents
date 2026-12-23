import UniformPoweredDescendantSteering
namespace ShortPoweredMenu
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open DescendantReserveDichotomy DescendantPoweredReserve UniformPoweredDescendantSteering
set_option maxHeartbeats 11000000

/-- A p-return of length at most p for every prime base s≠p.
The length p handles bases congruent to one; otherwise Fermat's
theorem gives the length p−1. -/
theorem active_length_le {p s:ℕ} (hp:p.Prime) (hs:s.Prime) (hsp:s≠p):
    ∃T:ℕ,0<T∧T≤p∧p∣G s T:=by
  by_cases h:p∣s-1
  · have hm:s%p=1:=(mod_one_iff_dvd_sub_one hp.one_lt hs.pos).mpr h
    refine ⟨p,hp.pos,le_rfl,Nat.dvd_of_mod_eq_zero ?_⟩
    rw [G_mod_one hp.one_lt hm,Nat.mod_self]
  · have hF:=natural_fermat hp hs.pos (fun hD=>hsp ((Nat.prime_dvd_prime_iff_eq hp hs).mp hD).symm)
    have hD:p∣(s-1)*G s (p-1):=by rwa [G_sub_one s (p-1) hs.one_lt.le]
    exact ⟨p-1,by have:=hp.two_le;omega,Nat.sub_le _ _,(hp.dvd_mul.mp hD).resolve_left h⟩

theorem credit_p_step {p s T:ℕ} (hp:p.Prime) (hp3:3≤p) (hs:s.Prime)
    (hT:0<T) (hP:p∣G s T):v p (G s (T*p))=v p (G s T)+1:=by
  have h:=UniformOddTowerSize.carry_active hp (by omega) hs.one_lt hT (Nat.mul_pos hT hp.pos) hP (dvd_mul_right T p)
  rwa [Nat.mul_div_cancel_left _ hT,show v p p=1 from hp.factorization_self] at h

theorem credit_q_step {p q s T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p) (hs:s.Prime)
    (hT:0<T) (hQ:q∣G s T):v q (G s (T*p))=v q (G s T):=by
  have h:=UniformOddTowerSize.carry_active hq (by omega) hs.one_lt hT (Nat.mul_pos hT hp.pos) hQ (dvd_mul_right T p)
  have hz:v q p=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
  rwa [Nat.mul_div_cancel_left _ hT,hz,add_zero] at h

/-- At most one activation of q occurs while taking successive
p-multiples of an active receiver length. Thus independent steering
needs lengths no greater than p³, regardless of the size of q. -/
theorem short_lengths {p q s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hs:s.Prime) (hsp:s≠p):
    ∃T:ℕ,0<T∧T*p≤p^3∧v p (G s (T*p))=v p (G s T)+1∧v q (G s (T*p))=v q (G s T):=by
  obtain ⟨L,hL,hLp,hP⟩:=active_length_le hp hs hsp
  have hLpp: L*p≤p^2:=by simpa [pow_two] using Nat.mul_le_mul_right p hLp
  have hLppp:L*p*p≤p^3:=by simpa [pow_succ] using Nat.mul_le_mul_right p hLpp
  have hSmall:L*p≤p^3:=hLpp.trans (Nat.pow_le_pow_right hp.pos (by decide :2≤3))
  by_cases hQ:q∣G s L
  · exact ⟨L,hL,hSmall,credit_p_step hp hp3 hs hL hP,credit_q_step hp hq hpq hp3 hs hL hQ⟩
  by_cases hQ':q∣G s (L*p)
  · have hL2:0<L*p:=Nat.mul_pos hL hp.pos
    exact ⟨L*p,hL2,hLppp,credit_p_step hp hp3 hs hL2 (period_funding hP),credit_q_step hp hq hpq hp3 hs hL2 hQ'⟩
  · exact ⟨L,hL,hSmall,credit_p_step hp hp3 hs hL hP,by rw [show v q (G s L)=0 from Nat.factorization_eq_zero_of_not_dvd hQ,show v q (G s (L*p))=0 from Nat.factorization_eq_zero_of_not_dvd hQ']⟩

/-- If p does not divide q−1 then multiplication by p cannot
activate a q-return. This further reduces the maximum length to p². -/
theorem sharper_lengths {p q s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hs:s.Prime) (hsp:s≠p) (hsq:s≠q) (hN:¬p∣q-1):
    ∃T:ℕ,0<T∧T*p≤p^2∧v p (G s (T*p))=v p (G s T)+1∧v q (G s (T*p))=v q (G s T):=by
  obtain ⟨T,hT,hTp,hP⟩:=active_length_le hp hs hsp
  have hBound:T*p≤p^2:=by simpa [pow_two] using Nat.mul_le_mul_right p hTp
  refine ⟨T,hT,hBound,credit_p_step hp hp3 hs hT hP,?_⟩
  by_cases hQ:q∣G s T
  · exact credit_q_step hp hq hpq hp3 hs hT hQ
  have hQ':¬q∣G s (T*p):=by
    obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hs hq hsq
    have hG:g∣q.totient*q:=(hGate _).mp (geom_return ((Nat.coprime_primes hs hq).mpr hsq))
    have hNo:¬p∣g:=by
      intro h
      have hD:=h.trans hG
      rw [Nat.totient_prime hq] at hD
      rcases hp.dvd_mul.mp hD with h|h
      · exact hN h
      · exact (ne_of_lt hpq) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have hC:g.Coprime p:=((hp.coprime_iff_not_dvd).mpr hNo).symm
    intro h
    exact hQ ((hGate _).mpr (hC.dvd_of_dvd_mul_right ((hGate _).mp h)))
  rw [show v q (G s T)=0 from Nat.factorization_eq_zero_of_not_dvd hQ,show v q (G s (T*p))=0 from Nat.factorization_eq_zero_of_not_dvd hQ']

/-- Any funded descendant with M paid powers can supply an all-a
source strip using lengths with the same q-charge and adjacent
p-charges, even if q is inactive in both lengths. -/
theorem paid_adjacent {p q F d R s T M:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (hF:0<F) (hFund:F∣G q d)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hs:s.Prime) (hsp:s≠p) (hsq:s≠q)
    (hRs:R.Coprime s) (hT:0<T) (hM:T*p-1≤M)
    (hPstep:v p (G s (T*p))=v p (G s T)+1) (hQstep:v q (G s (T*p))=v q (G s T))
    (hStock:s^M*R∣F*sig R):
    ∃c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let U:=R*s^(T-1)
  let V:=R*s^(T*p-1)
  have hTp:0<T*p:=Nat.mul_pos hT hp.pos
  have hsC:s.Coprime (p*q):=RootPairCoupon.root_coprime hp hq hs hsp hsq
  have hUS:sig U=sig R*G s T:=by unfold U;rw [sigmul (hRs.pow_right _),gpow hs,show T-1+1=T by omega]
  have hVS:sig V=sig R*G s (T*p):=by unfold V;rw [sigmul (hRs.pow_right _),gpow hs,show T*p-1+1=T*p by omega]
  have hUV:v q (sig U)=v q (sig V):=by rw [hUS,hVS,v_mul (sig_pos hR) (Gpos _ _ hT),v_mul (sig_pos hR) (Gpos _ _ hTp),hQstep]
  have hUVp:v p (sig V)=v p (sig U)+1:=by rw [hUS,hVS,v_mul (sig_pos hR) (Gpos _ _ hT),v_mul (sig_pos hR) (Gpos _ _ hTp),hPstep];omega
  have hU:0<U:=Nat.mul_pos hR (pow_pos hs.pos _)
  have hV:0<V:=Nat.mul_pos hR (pow_pos hs.pos _)
  have hUC:U.Coprime (p*q):=hRC.mul_left (hsC.pow_left _)
  have hVC:V.Coprime (p*q):=hRC.mul_left (hsC.pow_left _)
  have hE:T-1≤M:=by have h:=Nat.le_mul_of_pos_right T hp.pos;omega
  have hUD:U∣F*sig R:=by
    unfold U
    exact (mul_comm R _ ▸ Nat.mul_dvd_mul (pow_dvd_pow s hE) (dvd_refl R)).trans hStock
  have hVD:V∣F*sig R:=by
    unfold V
    exact (mul_comm R _ ▸ Nat.mul_dvd_mul (pow_dvd_pow s hM) (dvd_refl R)).trans hStock
  have hUP:Den U∣F:=(ResidualPoweredCoupon.paid_iff hU hF).mpr (by rw [hUS,←mul_assoc];exact dvd_mul_of_dvd_left hUD _)
  have hVP:Den V∣F:=(ResidualPoweredCoupon.paid_iff hV hF).mpr (by rw [hVS,←mul_assoc];exact dvd_mul_of_dvd_left hVD _)
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hDiff:v p (sig U)%g≠v p (sig V)%g:=by rw [hUVp];exact AdaptiveBinaryMenu.succ_residue_ne hg
  refine ⟨v q (sig U),?_⟩
  intro a b ha hb hPeriod
  have hFull:F∣G q (b+v q (sig U)+1):=hFund.trans (by obtain ⟨k,hk⟩:=hPeriod;rw [hk];exact period_funding (dvd_refl _))
  exact two_modes hp hq hpq ha hb hg hGate hU hV hUC hVC hUV hDiff (hUP.trans hFull) (hVP.trans hFull)

theorem paid_short_period {p q F d R s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hF:0<F) (hFund:F∣G q d) (hR:0<R) (hRC:R.Coprime (p*q))
    (hs:s.Prime) (hsp:s≠p) (hsq:s≠q) (hRs:R.Coprime s)
    (hStock:s^(p^3-1)*R∣F*sig R):
    ∃c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hL,hP,hQ⟩:=short_lengths hp hq hpq hp3 hs hsp
  exact paid_adjacent hp hq hpq hF hFund hR hRC hs hsp hsq hRs hT (Nat.sub_le_sub_right hL _) hP hQ hStock

theorem paid_sharper_period {p q F d R s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hN:¬p∣q-1) (hF:0<F) (hFund:F∣G q d) (hR:0<R) (hRC:R.Coprime (p*q))
    (hs:s.Prime) (hsp:s≠p) (hsq:s≠q) (hRs:R.Coprime s)
    (hStock:s^(p^2-1)*R∣F*sig R):
    ∃c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  obtain ⟨T,hT,hL,hP,hQ⟩:=sharper_lengths hp hq hpq hp3 hs hsp hsq hN
  exact paid_adjacent hp hq hpq hF hFund hR hRC hs hsp hsq hRs hT (Nat.sub_le_sub_right hL _) hP hQ hStock

/-- Uniform reserve threshold depends only on p (and whether p divides q−1). -/
def shortBudget (p q:ℕ):ℕ:=if p∣q-1 then p^3-1 else p^2-1

theorem short_budget_period {p q F d R s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hF:0<F) (hFund:F∣G q d) (hR:0<R) (hRC:R.Coprime (p*q))
    (hs:s.Prime) (hsp:s≠p) (hsq:s≠q) (hRs:R.Coprime s)
    (hStock:s^(shortBudget p q)*R∣F*sig R):
    ∃c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  by_cases h:p∣q-1
  · exact paid_short_period hp hq hpq hp3 hF hFund hR hRC hs hsp hsq hRs (by simpa [shortBudget,h] using hStock)
  · exact paid_sharper_period hp hq hpq hp3 h hF hFund hR hRC hs hsp hsq hRs (by simpa [shortBudget,h] using hStock)

/-- A large root needs only p²−1 (or p³−1) copies of an unused
descendant, or the same number of dyadic credits, to give a
whole infinite source-period family. The only remaining alternative
is an arbitrarily specified high target charge. -/
theorem short_rooted_dichotomy {p q K d r:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q)
    (hrD:r∣G q d) (hrBig:stockBound p q K (shortBudget p q) (shortBudget p q)<r):
    (∃ c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b) ∨
      ∃ H:ℕ,Rooted p q r H∧(p^K∣sig H∨q^K∣sig H):=by
  obtain ⟨H,hH,hChoice⟩:=large_root_reserve (K:=K) (M:=shortBudget p q) hp hq (shortBudget p q) r hr hrp hrq hr2 hrBig
  obtain ⟨hHpos,hHC,hH2,hPaid,hBound⟩:=hH
  rcases hChoice with hCredit|hReserve
  · rcases hCredit with hBinary|hP|hQ
    · left
      have hDebt:H∣r*sig H:=(ResidualPoweredCoupon.paid_iff hHpos hr.pos).mp hPaid
      have hStock:2^(shortBudget p q)*H∣r*sig H:=(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hBinary _) hDebt
      exact short_budget_period hp hq hpq hp3 hr.pos hrD hHpos hHC Nat.prime_two (by omega) (by omega) hH2 hStock
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inl hP⟩
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inr hQ⟩
  · obtain ⟨s,hs,_hs2,hsp,hsq,_hsr,hHs,hStock⟩:=hReserve
    exact Or.inl (short_budget_period hp hq hpq hp3 hr.pos hrD hHpos hHC hs hsp hsq hHs hStock)

#print axioms short_rooted_dichotomy
#print axioms short_lengths
#print axioms sharper_lengths
#print axioms paid_short_period
#print axioms paid_sharper_period
end ShortPoweredMenu
