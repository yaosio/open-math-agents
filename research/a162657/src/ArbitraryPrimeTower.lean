import RevisitNeutralPeriod
namespace ArbitraryPrimeTower
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
set_option maxHeartbeats 12000000

/-- Conversion from a reduced-denominator witness to an exact
positive paid ledger with coprime residual. -/
theorem ledger_of_den {m N:ℕ} (hm:0<m) (hD:Den m=N):
    ∃Z:ℕ,0<Z∧N*sig m=m*Z∧N.Coprime Z:=by
  let g:=m.gcd (sig m)
  let Z:=sig m/g
  have hg:0<g:=Nat.gcd_pos_of_pos_left _ hm
  have hN:N=m/g:=by rw [←hD];unfold Den;exact den_gcd hm
  have hM:g*N=m:=by rw [hN];exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hS:g*Z=sig m:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hZ:0<Z:=Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hS;exact (sig_pos hm).ne' hS.symm)
  refine ⟨Z,hZ,?_,?_⟩
  · have he:N*(g*Z)=(g*N)*Z:=by ring
    rwa [hS,hM] at he
  · rw [hN]
    exact Nat.coprime_div_gcd_div_gcd hg

/-- This tower extension is valid for ANY specified prime p, even
if it already divides the witness, numerator or old denominator.
No fresh-prime or bounded-support hypothesis. A whole arithmetic
progression of added exponents is realizable using one changed row.
The progression condition is sufficient, not every exponent. -/
theorem tower_from_ledger {m N Z p:ℕ} (hm:0<m) (hN:0<N) (hZ:0<Z)
    (hLedger:N*sig m=m*Z) (hAccept:N.Coprime Z) (hp:p.Prime):
    ∃T:ℕ,0<T∧∀a:ℕ,0<a→T∣a+v p Z→∃m':ℕ,0<m'∧Den m'=p^a*N:=by
  classical
  let e:=v p m
  obtain ⟨R,hR,hC,hForm⟩:=RevisitDecision.factor_split hm hp
  change m=p^e*R at hForm
  let S:=N.primeFactors.erase p
  have hS:∀r∈S,r.Prime∧r≠p:=fun r hr=>⟨(Nat.mem_primeFactors.mp (mem_erase.mp hr).2).1,(mem_erase.mp hr).1⟩
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=Z) hp (by omega:0<e+1)
  obtain ⟨M,hM,hSafe⟩:=RevisitNeutralPeriod.protected_period hp (by omega:0<e+1) S hS
  let T:=g*M
  refine ⟨T,Nat.mul_pos hg hM,?_⟩
  intro a ha hT
  let d:=a+v p Z
  have hd:0<d:=by unfold d;omega
  have hgD:g∣d:=(dvd_mul_right _ _).trans hT
  have hMD:M∣d:=(dvd_mul_left _ _).trans hT
  have hOld:G p (e+1)∣Z*G p (e+1+d):=(hGate _).mpr (Nat.dvd_add hgL hgD)
  have hScaledOld:G p (e+1)∣(p^a*Z)*G p (e+d+1):=by
    rw [show e+d+1=e+1+d by omega,show p^a*Z*G p (e+1+d)=p^a*(Z*G p (e+1+d)) by ring]
    exact dvd_mul_of_dvd_right hOld _
  have hPow0:p^(v p Z)∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr le_rfl
  have hPay:p^d∣p^a*Z:=by unfold d;rw [pow_add];exact Nat.mul_dvd_mul_left _ hPow0
  have hCop:(p^d).Coprime (G p (e+1)):=(RankThreeSaturationHigh.geom_coprime_pow hp (by omega)).symm
  have hLegal:p^d*G p (e+1)∣(p^a*Z)*G p (e+d+1):=
    hCop.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left hPay _) hScaledOld
  obtain ⟨W,hW⟩:=hLegal
  have hEq:(p^a*Z)*G p (e+d+1)=W*p^d*G p (e+1):=by rw [hW];ring
  have hSc:0<p^a*Z:=Nat.mul_pos (pow_pos hp.pos _) hZ
  have hW0:0<W:=hSc.trans (RevisitPaidTransition.stock_increase hp.two_le hd hSc hEq)
  have hLedger':(p^a*N)*sig m=m*(p^a*Z):=by
    calc
      _=p^a*(N*sig m):=by ring
      _=p^a*(m*Z):=by rw [hLedger]
      _=_:=by ring
  have hNew:=RevisitPaidTransition.ledger_step hp hR hC hForm hLedger' hEq
  have hPNo:¬p∣W:=by
    have hV:=RevisitNeutralPeriod.valuation_balance (r:=p) hp hSc hW0 hEq
    have h0:v p (G p (e+d+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
    have h1:v p (G p (e+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
    rw [v_mul (pow_pos hp.pos _) hZ,v_qpow hp,h0,h1] at hV
    simp at hV
    have hv:v p W=0:=by unfold d at hV;omega
    intro h
    have hh:=hp.factorization_pos_of_dvd hW0.ne' h
    change 0<v p W at hh
    omega
  have hOther:∀r∈S,¬r∣W:=by
    intro r hr
    obtain ⟨hPr,hne⟩:=hS r hr
    have hrN:r∣N:=(Nat.mem_primeFactors.mp (mem_erase.mp hr).2).2.1
    have hrZ:¬r∣Z:=((hPr.coprime_iff_not_dvd).mp (hAccept.of_dvd_left hrN))
    have hrNo:¬r∣p^a*Z:=by
      intro h
      rcases hPr.dvd_mul.mp h with hh|hh
      · exact hne ((Nat.prime_dvd_prime_iff_eq hPr hp).mp (hPr.dvd_of_dvd_pow hh))
      · exact hrZ hh
    have hQuiet:v r (G p (e+d+1))=v r (G p (e+1)):=by
      rw [show e+d+1=e+1+d by omega]
      exact hSafe d hMD r hr
    exact (RevisitNeutralPeriod.clear_row_iff hPr hp hne hSc hW0 hrNo hEq).mpr hQuiet
  have hAll:(p^a*N).Coprime W:=by
    show (p^a*N).gcd W=1
    by_contra! h
    obtain ⟨r,hr,hd⟩:=Nat.exists_prime_and_dvd h
    have hrN:=hd.trans (Nat.gcd_dvd_left (p^a*N) W)
    have hrW:=hd.trans (Nat.gcd_dvd_right (p^a*N) W)
    by_cases hrp:r=p
    · subst r;exact hPNo hrW
    · have hN':r∣N:=(hr.dvd_mul.mp hrN).resolve_left (fun h=>hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)))
      have hrS:r∈S:=mem_erase.mpr ⟨hrp,Nat.mem_primeFactors.mpr ⟨hr,hN',hN.ne'⟩⟩
      exact hOther r hrS hrW
  let m':=m*p^d
  have hm':0<m':=Nat.mul_pos hm (pow_pos hp.pos _)
  have hN':0<p^a*N:=Nat.mul_pos (pow_pos hp.pos _) hN
  have hRatio:(sig m':ℚ)/m'=(W:ℚ)/(p^a*N:ℕ):=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have he:sig m'*(p^a*N)=W*m':=by rw [mul_comm (sig m')];exact hNew.trans (mul_comm _ _)
    exact_mod_cast he
  refine ⟨m',hm',?_⟩
  unfold Den
  rw [hRatio,den_gcd hN',hAll.gcd_eq_one,Nat.div_one]

/-- Every attained denominator has an entire exponent progression
of extensions by every prime, without requiring that prime be
fresh. This is a genuine uniform tower theorem, not universality. -/
theorem arbitrary_prime_progression {m N p:ℕ} (hm:0<m) (hN:0<N) (hD:Den m=N) (hp:p.Prime):
    ∃a0 T:ℕ,0<a0∧0<T∧∀j:ℕ,∃m':ℕ,0<m'∧Den m'=p^(a0+T*j)*N:=by
  obtain ⟨Z,hZ,hLedger,hC⟩:=ledger_of_den hm hD
  obtain ⟨T,hT,hTower⟩:=tower_from_ledger hm hN hZ hLedger hC hp
  let a0:=T*(v p Z+1)-v p Z
  have hBig:v p Z<T*(v p Z+1):=by
    calc
      _<v p Z+1:=Nat.lt_succ_self _
      _≤_:=Nat.le_mul_of_pos_left _ hT
  have ha0:0<a0:=by unfold a0;omega
  have hA:a0+v p Z=T*(v p Z+1):=by unfold a0;omega
  refine ⟨a0,T,ha0,hT,?_⟩
  intro j
  apply hTower (a0+T*j) (by omega)
  refine ⟨v p Z+1+j,?_⟩
  calc
    _=a0+v p Z+T*j:=by ring
    _=T*(v p Z+1)+T*j:=by rw [hA]
    _=_:=by ring

#print axioms tower_from_ledger
#print axioms arbitrary_prime_progression
end ArbitraryPrimeTower
