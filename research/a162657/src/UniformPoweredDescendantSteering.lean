import DescendantPoweredReserve
namespace UniformPoweredDescendantSteering
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
open DescendantReserveDichotomy DescendantPoweredReserve
set_option maxHeartbeats 13000000

/-- A common return length for ANY prime base not in the target pair.
Euler's theorem and geometric concatenation ensure both target
primes divide this row, including the base ≡1 cases. -/
def length (p q:ℕ):ℕ:=(p*q).totient*(p*q)
def budget (p q:ℕ):ℕ:=length p q*p-1

theorem len_pos {p q:ℕ} (hp:p.Prime) (hq:q.Prime):0<length p q:=
  Nat.mul_pos (Nat.totient_pos.mpr (Nat.mul_pos hp.pos hq.pos)) (Nat.mul_pos hp.pos hq.pos)

/-- Two funded modes with the same source charge and different receiver
residues suffice. Unlike an unshifted neutral palette, the common
source charge may be positive. -/
theorem two_modes {p q a b g H J:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q)
    (ha:0<a) (hb:0<b) (_hg:2≤g) (hGate:∀ l:ℕ,q∣G p l↔g∣l)
    (hH:0<H) (hJ:0<J) (hHC:H.Coprime (p*q)) (hJC:J.Coprime (p*q))
    (hQ:v q (sig H)=v q (sig J))
    (hDiff:v p (sig H)%g≠v p (sig J)%g)
    (hPay:Den H∣G q (b+v q (sig H)+1))
    (hPayJ:Den J∣G q (b+v q (sig H)+1)):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let y:=b+v q (sig H)
  let X:=a+v p (G q (y+1))+1
  have hChoose:¬g∣X+v p (sig H) ∨ ¬g∣X+v p (sig J):=by
    by_contra h
    push Not at h
    have he:Nat.ModEq g (X+v p (sig H)) (X+v p (sig J)):=
      (Nat.modEq_zero_iff_dvd.mpr h.1).trans (Nat.modEq_zero_iff_dvd.mpr h.2).symm
    exact hDiff (Nat.ModEq.add_left_cancel' X he)
  rcases hChoose with hGood|hGood
  · let x:=a+v p (G q (y+1))+v p (sig H)
    have hx:x+1=X+v p (sig H):=by unfold x X;omega
    have hV:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>hGood (hx ▸ (hGate (x+1)).mp h))
    refine ⟨p^x*q^y*H,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hH,?_⟩
    exact (PairFundedModes.funded_ledger hp hq hpq ha hb hH hHC).mpr
      ⟨rfl,by rw [hV];unfold y;omega,hPay.trans (dvd_mul_left _ _)⟩
  · let x:=a+v p (G q (y+1))+v p (sig J)
    have hx:x+1=X+v p (sig J):=by unfold x X;omega
    have hV:v q (G p (x+1))=0:=Nat.factorization_eq_zero_of_not_dvd (fun h=>hGood (hx ▸ (hGate (x+1)).mp h))
    refine ⟨p^x*q^y*J,Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) hJ,?_⟩
    exact (PairFundedModes.funded_ledger hp hq hpq ha hb hJ hJC).mpr
      ⟨rfl,by rw [hV];unfold y;omega,hPayJ.trans (dvd_mul_left _ _)⟩

/-- A single unused funded prime-power, of any prime base outside the
target pair, supplies two exact LTE steering modes. The proof permits
arbitrary already-paid blocks R, including cyclic ones. -/
theorem paid_power_period_length {p q F d R s T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hF:0<F) (hFund:F∣G q d) (_hd:0<d)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hs:s.Prime) (hsp:s≠p) (hsq:s≠q)
    (hRs:R.Coprime s) (hT:0<T) (hP:p∣G s T) (hQ:q∣G s T)
    (hStock:s^(T*p-1)*R∣F*sig R):
    ∀a b:ℕ,0<a→0<b→d∣b+v q (sig R)+v q (G s T)+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let U:=R*s^(T-1)
  let V:=R*s^(T*p-1)
  have hTp:0<T*p:=Nat.mul_pos hT hp.pos
  have hsC:s.Coprime (p*q):=RootPairCoupon.root_coprime hp hq hs hsp hsq
  have hStep:v p (G s (T*p))=v p (G s T)+1:=by
    have h:=UniformOddTowerSize.carry_active hp (by omega) hs.one_lt hT hTp hP (dvd_mul_right T p)
    rwa [Nat.mul_div_cancel_left _ hT,show v p p=1 from hp.factorization_self] at h
  have hQstep:v q (G s (T*p))=v q (G s T):=by
    have h:=UniformOddTowerSize.carry_active hq (by omega) hs.one_lt hT hTp hQ (dvd_mul_right T p)
    have hz:v q p=0:=Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp.pos hpq)
    rwa [Nat.mul_div_cancel_left _ hT,hz,add_zero] at h
  have hUS:sig U=sig R*G s T:=by unfold U;rw [sigmul (hRs.pow_right _),gpow hs,show T-1+1=T by omega]
  have hVS:sig V=sig R*G s (T*p):=by unfold V;rw [sigmul (hRs.pow_right _),gpow hs,show T*p-1+1=T*p by omega]
  have hUV:v q (sig U)=v q (sig V):=by rw [hUS,hVS,v_mul (sig_pos hR) (Gpos _ _ hT),v_mul (sig_pos hR) (Gpos _ _ hTp),hQstep]
  have hUVp:v p (sig V)=v p (sig U)+1:=by rw [hUS,hVS,v_mul (sig_pos hR) (Gpos _ _ hT),v_mul (sig_pos hR) (Gpos _ _ hTp),hStep];omega
  have hU:0<U:=Nat.mul_pos hR (pow_pos hs.pos _)
  have hV:0<V:=Nat.mul_pos hR (pow_pos hs.pos _)
  have hUC:U.Coprime (p*q):=hRC.mul_left (hsC.pow_left _)
  have hVC:V.Coprime (p*q):=hRC.mul_left (hsC.pow_left _)
  have hE:T-1≤T*p-1:=by
    have h:=Nat.le_mul_of_pos_right T hp.pos
    omega
  have hUD:U∣F*sig R:=by
    unfold U
    exact (mul_comm R _ ▸ Nat.mul_dvd_mul (pow_dvd_pow s hE) (dvd_refl R)).trans hStock
  have hVD:V∣F*sig R:=by unfold V;simpa [mul_comm] using hStock
  have hUP:Den U∣F:=(ResidualPoweredCoupon.paid_iff hU hF).mpr (by rw [hUS,←mul_assoc];exact dvd_mul_of_dvd_left hUD _)
  have hVP:Den V∣F:=(ResidualPoweredCoupon.paid_iff hV hF).mpr (by rw [hVS,←mul_assoc];exact dvd_mul_of_dvd_left hVD _)
  obtain ⟨g,hg,hGate⟩:=OneCarrierWindow.exact_gate hp hq (ne_of_lt hpq)
  have hDiff:v p (sig U)%g≠v p (sig V)%g:=by
    intro h
    rw [hUVp] at h
    have he:Nat.ModEq g (v p (sig U)+0) (v p (sig U)+1):=by simpa [Nat.ModEq] using h
    have hD:g∣1:=Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (v p (sig U)) he).symm
    exact (Nat.not_dvd_of_pos_of_lt (by decide :0<1) (by omega)) hD
  intro a b ha hb hPeriod
  have hUCredit:v q (sig U)=v q (sig R)+v q (G s T):=by rw [hUS,v_mul (sig_pos hR) (Gpos _ _ hT)]
  have hFull:F∣G q (b+v q (sig U)+1):=hFund.trans (by
    rw [hUCredit,←add_assoc]
    obtain ⟨k,hk⟩:=hPeriod;rw [hk];exact period_funding (dvd_refl _))
  exact two_modes hp hq hpq ha hb hg hGate hU hV hUC hVC hUV hDiff (hUP.trans hFull) (hVP.trans hFull)


/-- A uniform length exists for any eligible prime base. -/
theorem paid_power_period {p q F d R s:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hF:0<F) (hFund:F∣G q d) (hd:0<d)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hs:s.Prime) (hsp:s≠p) (hsq:s≠q)
    (hRs:R.Coprime s) (hStock:s^(budget p q)*R∣F*sig R):
    ∃c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  let T:=length p q
  have hBoth:p*q∣G s T:=geom_return (RootPairCoupon.root_coprime hp hq hs hsp hsq)
  refine ⟨v q (sig R)+v q (G s T),?_⟩
  intro a b ha hb hPeriod
  exact paid_power_period_length hp hq hpq hp3 hF hFund hd hR hRC hs hsp hsq hRs
    (len_pos hp hq) ((dvd_mul_right p q).trans hBoth) ((dvd_mul_left q p).trans hBoth)
    hStock a b ha hb (by simpa [Nat.add_assoc] using hPeriod)

/-- With a deeper paid prime-power reserve we can independently
choose the larger-source shift over an entire consecutive interval,
while always preserving two adjacent receiver steering modes.
The stock cost is explicitly exponential in the interval length. -/
theorem paid_power_menu {p q F d R s T J:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (hF:0<F) (hFund:F∣G q d) (hd:0<d)
    (hR:0<R) (hRC:R.Coprime (p*q)) (hs:s.Prime) (hsp:s≠p) (hsq:s≠q)
    (hRs:R.Coprime s) (hT:0<T) (hP:p∣G s T) (hQ:q∣G s T)
    (hStock:s^(T*q^J*p-1)*R∣F*sig R):
    ∀i:ℕ,i≤J→∀a b:ℕ,0<a→0<b→d∣b+v q (sig R)+v q (G s T)+i+1→∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  intro i hi a b ha hb hPeriod
  let U:=T*q^i
  have hU:0<U:=Nat.mul_pos hT (pow_pos hq.pos _)
  have hUB:U∣T*q^J:=(Nat.mul_dvd_mul_left T (pow_dvd_pow q hi))
  have hE:U*p-1≤T*q^J*p-1:=Nat.sub_le_sub_right (Nat.mul_le_mul_right p (Nat.le_of_dvd (Nat.mul_pos hT (pow_pos hq.pos _)) hUB)) _
  have hStock':s^(U*p-1)*R∣F*sig R:=(Nat.mul_dvd_mul (pow_dvd_pow s hE) (dvd_refl R)).trans hStock
  have hP':p∣G s U:=period_funding hP
  have hQ':q∣G s U:=period_funding hQ
  have hCredit:v q (G s U)=v q (G s T)+i:=by
    have h:=UniformOddTowerSize.carry_active hq (by omega) hs.one_lt hT hU hQ (dvd_mul_right T (q^i))
    change v q (G s (T*q^i))=v q (G s T)+v q (T*q^i/T) at h
    rwa [Nat.mul_div_cancel_left _ hT,show v q (q^i)=i from Nat.factorization_pow_self hq] at h
  exact paid_power_period_length hp hq hpq hp3 hF hFund hd hR hRC hs hsp hsq hRs hU hP' hQ' hStock'
    a b ha hb (by rw [hCredit];rwa [←add_assoc])

/-- A sufficiently large single prime divisor of a source period
forces either an exact all-receiver-exponents progression or a
specific high target-charge obstruction. Neither a rich original
stock nor squarefree-only independent roots are required. -/
theorem rooted_period_or_target_charge {p q K d r:ℕ} (hp:p.Prime) (hq:q.Prime)
    (hpq:p<q) (hp3:3≤p) (hd:0<d) (hr:r.Prime) (hr2:r≠2) (hrp:r≠p) (hrq:r≠q)
    (hrD:r∣G q d) (hrBig:stockBound p q K (budget p q) (budget p q)<r):
    (∃ c:ℕ,∀a b:ℕ,0<a→0<b→d∣b+c+1→∃m:ℕ,0<m∧Den m=p^a*q^b) ∨
      ∃ H:ℕ,Rooted p q r H∧(p^K∣sig H∨q^K∣sig H):=by
  obtain ⟨H,hH,hChoice⟩:=large_root_reserve (K:=K) (M:=budget p q) hp hq (budget p q) r hr hrp hrq hr2 hrBig
  obtain ⟨hHpos,hHC,hH2,hPaid,hBound⟩:=hH
  rcases hChoice with hCredit|hReserve
  · rcases hCredit with hBinary|hP|hQ
    · left
      have hDebt:H∣r*sig H:=(ResidualPoweredCoupon.paid_iff hHpos hr.pos).mp hPaid
      have hStock:2^(budget p q)*H∣r*sig H:=(hH2.symm.pow_left _).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_right hBinary _) hDebt
      exact paid_power_period hp hq hpq hp3 hr.pos hrD hd hHpos hHC Nat.prime_two (by omega) (by omega) hH2 hStock
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inl hP⟩
    · exact Or.inr ⟨H,⟨hHpos,hHC,hH2,hPaid,hBound⟩,Or.inr hQ⟩
  · obtain ⟨s,hs,_hs2,hsp,hsq,_hsr,hHs,hStock⟩:=hReserve
    exact Or.inl (paid_power_period hp hq hpq hp3 hr.pos hrD hd hHpos hHC hs hsp hsq hHs hStock)

#print axioms two_modes
#print axioms paid_power_period
#print axioms rooted_period_or_target_charge
end UniformPoweredDescendantSteering
