import ArbitraryPrimeTower
namespace ArbitraryPrimeGrid
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset UniformPoweredDescendantSteering
set_option maxHeartbeats 12000000

/-- A one-row extension whose increment is a multiple of the old
length needs no locked numerator stock. All explicitly protected
external valuations can be preserved, while the chosen prime is
cleared exactly. The old ledger need not be accepting. -/
theorem neutral_row_discharge {m N Z p a d:ℕ} (hm:0<m) (hZ:0<Z)
    (hp:p.Prime) (ha:0<a) (hLedger:N*sig m=m*Z)
    (hd:d=a+v p Z) (hL:v p m+1∣d)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p)
    (hNeutral:∀r∈S,v r (G p (v p m+d+1))=v r (G p (v p m+1))):
    ∃W:ℕ,0<W∧(p^a*N)*sig (m*p^d)=(m*p^d)*W∧
      v p W=0∧(∀r∈S,v r W=v r Z)∧
      (∀r:ℕ,r≠p→v r (m*p^d)=v r m):=by
  obtain ⟨R,hR,hC,hForm⟩:=RevisitDecision.factor_split hm hp
  let e:=v p m
  have he:m=p^e*R:=hForm
  have hPay0:p^(v p Z)∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr le_rfl
  have hPay:p^d∣p^a*Z:=by rw [hd,pow_add];exact Nat.mul_dvd_mul_left _ hPay0
  have hDiv:e+1∣e+d+1:=by
    have hh:=Nat.dvd_add (dvd_refl (e+1)) hL
    simpa [add_comm d 1,add_assoc] using hh
  have hG:G p (e+1)∣G p (e+d+1):=by
    obtain ⟨k,hk⟩:=hDiv
    rw [hk,G_times]
    exact dvd_mul_right _ _
  obtain ⟨W,hW⟩:=Nat.mul_dvd_mul hPay hG
  have hEq:(p^a*Z)*G p (e+d+1)=W*p^d*G p (e+1):=by rw [hW];ring
  have hSc:0<p^a*Z:=Nat.mul_pos (pow_pos hp.pos _) hZ
  have hd0:0<d:=by omega
  have hW0:0<W:=hSc.trans (RevisitPaidTransition.stock_increase hp.two_le hd0 hSc hEq)
  have hOld:(p^a*N)*sig m=m*(p^a*Z):=by
    calc
      _=p^a*(N*sig m):=by ring
      _=p^a*(m*Z):=by rw [hLedger]
      _=_:=by ring
  have hNew:=RevisitPaidTransition.ledger_step hp hR hC he hOld hEq
  refine ⟨W,hW0,hNew,?_,?_,?_⟩
  · have hV:=RevisitNeutralPeriod.valuation_balance (r:=p) hp hSc hW0 hEq
    have h0:v p (G p (e+d+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
    have h1:v p (G p (e+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
    rw [v_mul (pow_pos hp.pos _) hZ,v_qpow hp,h0,h1] at hV
    simp at hV
    omega
  · intro r hr
    have hne: r≠p:=(hS r hr).2
    have hV:=RevisitNeutralPeriod.valuation_balance (r:=r) hp hSc hW0 hEq
    have hQuiet:v r (G p (e+d+1))=v r (G p (e+1)):=hNeutral r hr
    rw [v_mul (pow_pos hp.pos _) hZ,v_qpow hp] at hV
    simp [hne,hQuiet] at hV
    omega
  · intro r hr
    rw [v_mul hm (pow_pos hp.pos _),v_qpow hp,if_neg hr,add_zero]

/-- Simultaneous arbitrary-prime extension: from any attained N,
and ANY fixed finite set P of primes, there exist positive offsets
and periods such that every independently-varying exponent vector
in that Cartesian progression yields another attained denominator.
No freshness, disjoint-support, or target-size assumptions. -/
theorem grid_from_ledger {m N Z:ℕ} (hm:0<m) (hN:0<N) (hZ:0<Z)
    (hLedger:N*sig m=m*Z) (hAccept:N.Coprime Z)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime):
    ∃a0 T:ℕ→ℕ,(∀p∈P,0<a0 p∧0<T p)∧
      ∀k:ℕ→ℕ,∃m':ℕ,0<m'∧Den m'=N*∏p∈P,p^(a0 p+T p*k p):=by
  classical
  let S:=N.primeFactors∪P
  have hS:∀r∈S,r.Prime:=by
    intro r hr
    rcases mem_union.mp hr with h|h
    · exact (Nat.mem_primeFactors.mp h).1
    · exact hP r h
  have hEach:∀p:ℕ,∃T:ℕ,p∈P→0<T∧(v p m+1∣T)∧
      (∀d:ℕ,T∣d→∀r∈S,r≠p→v r (G p (v p m+d+1))=v r (G p (v p m+1))):=by
    intro p
    by_cases hp:p∈P
    · have hpP:=hP p hp
      obtain ⟨M,hM,hNeutral⟩:=RevisitNeutralPeriod.protected_period hpP (by omega:0<v p m+1)
        (S.erase p) (fun r hr=>⟨hS r (mem_erase.mp hr).2,(mem_erase.mp hr).1⟩)
      let T:=(v p m+1)*M
      refine ⟨T,fun _=>⟨Nat.mul_pos (by omega) hM,dvd_mul_right _ _,?_⟩⟩
      intro d hd r hr hrp
      have hMD:M∣d:=(dvd_mul_left _ _).trans hd
      have hh:=hNeutral d hMD r (mem_erase.mpr ⟨hrp,hr⟩)
      simpa [add_assoc,add_comm d 1] using hh
    · exact ⟨1,fun h=>False.elim (hp h)⟩
  choose T hT using hEach
  let a0 (p:ℕ):ℕ:=T p*(v p Z+1)-v p Z
  have hA0 (p:ℕ) (hp:p∈P):0<a0 p∧a0 p+v p Z=T p*(v p Z+1):=by
    have hh:v p Z+1≤T p*(v p Z+1):=Nat.le_mul_of_pos_left _ (hT p hp).1
    unfold a0
    omega
  refine ⟨a0,T,fun p hp=>⟨(hA0 p hp).1,(hT p hp).1⟩,?_⟩
  intro k
  let a (p:ℕ):ℕ:=a0 p+T p*k p
  have ha (p:ℕ) (hp:p∈P):0<a p:=by have hh:=(hA0 p hp).1;unfold a;omega
  have hAdiv (p:ℕ) (hp:p∈P):T p∣a p+v p Z:=by
    refine ⟨v p Z+1+k p,?_⟩
    unfold a
    calc
      _=a0 p+v p Z+T p*k p:=by ring
      _=T p*(v p Z+1)+T p*k p:=by rw [(hA0 p hp).2]
      _=_:=by ring
  have hInd:∀U:Finset ℕ,U⊆P→∃M W:ℕ,0<M∧0<W∧
      (N*∏p∈U,p^a p)*sig M=M*W∧
      (∀r∈S,v r W=if r∈U then 0 else v r Z)∧
      (∀r∈P,r∉U→v r M=v r m):=by
    intro U
    induction U using Finset.induction_on with
    | empty=>
      intro _
      exact ⟨m,Z,hm,hZ,by simpa using hLedger,by simp,by simp⟩
    | @insert p U hpU ih=>
      intro hUP
      have hpP:p∈P:=hUP (mem_insert_self _ _)
      have hU:U⊆P:=fun r hr=>hUP (mem_insert_of_mem hr)
      obtain ⟨M,W,hM,hW,hEq,hV,hE⟩:=ih hU
      have hpS:p∈S:=mem_union.mpr (Or.inr hpP)
      have hVp:v p W=v p Z:=by rw [hV p hpS,if_neg hpU]
      have hEp:v p M=v p m:=hE p hpP hpU
      let d:=a p+v p W
      have hDT:T p∣d:=by unfold d;rw [hVp];exact hAdiv p hpP
      have hL:v p M+1∣d:=by rw [hEp];exact (hT p hpP).2.1.trans hDT
      have hNeu:∀r∈S.erase p,v r (G p (v p M+d+1))=v r (G p (v p M+1)):=by
        intro r hr
        rw [hEp]
        exact (hT p hpP).2.2 d hDT r (mem_erase.mp hr).2 (mem_erase.mp hr).1
      obtain ⟨W',hW',hEq',hVp',hOther,hM'⟩:=neutral_row_discharge (N:=N*∏r∈U,r^a r)
        hM hW (hP p hpP) (ha p hpP) hEq (d:=d) rfl hL (S.erase p)
        (fun r hr=>⟨hS r (mem_erase.mp hr).2,(mem_erase.mp hr).1⟩) hNeu
      have hd0:0<d:=by have hh:=ha p hpP;unfold d;omega
      refine ⟨M*p^d,W',Nat.mul_pos hM (pow_pos (hP p hpP).pos _),hW',?_,?_,?_⟩
      · rw [prod_insert hpU,show N*(p^a p*∏r∈U,r^a r)=p^a p*(N*∏r∈U,r^a r) by ring]
        exact hEq'
      · intro r hr
        by_cases he:r=p
        · subst r;rw [hVp',if_pos (mem_insert_self _ _)]
        · have hR:r∈S.erase p:=mem_erase.mpr ⟨he,hr⟩
          rw [hOther r hR,hV r hr]
          simp [he]
      · intro r hr hrU
        have hne:r≠p:=fun h=>hrU (h ▸ mem_insert_self _ _)
        have hrU':r∉U:=fun h=>hrU (mem_insert_of_mem h)
        exact (hM' r hne).trans (hE r hr hrU')
  obtain ⟨M,W,hM,hW,hEq,hV,_⟩:=hInd P (subset_rfl)
  let N':=N*∏p∈P,p^a p
  have hN':0<N':=Nat.mul_pos hN (prod_pos fun p hp=>pow_pos (hP p hp).pos _)
  have hAll:N'.Coprime W:=by
    show N'.gcd W=1
    by_contra! h
    obtain ⟨r,hr,hd⟩:=Nat.exists_prime_and_dvd h
    have hrN:=hd.trans (Nat.gcd_dvd_left N' W)
    have hrW:=hd.trans (Nat.gcd_dvd_right N' W)
    have hrS:r∈S:=by
      unfold N' at hrN
      rcases hr.dvd_mul.mp hrN with h|h
      · exact mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨hr,h,hN.ne'⟩))
      · have hProd:∀U:Finset ℕ,r∣∏p∈U,p^a p→∃p∈U,r∣p^a p:=by
          intro U
          induction U using Finset.induction_on with
          | empty=>intro h;exact False.elim (hr.not_dvd_one (by simpa using h))
          | @insert p U hpU ih=>
            intro h
            rw [prod_insert hpU] at h
            rcases hr.dvd_mul.mp h with h1|h2
            · exact ⟨p,mem_insert_self _ _,h1⟩
            · obtain ⟨q,hq,hQ⟩:=ih h2
              exact ⟨q,mem_insert_of_mem hq,hQ⟩
        obtain ⟨p,hp,hD⟩:=hProd P h
        have he:r=p:=(Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp (hr.dvd_of_dvd_pow hD)
        exact mem_union.mpr (Or.inr (he ▸ hp))
    have hZero:v r W=0:=by
      rw [hV r hrS]
      by_cases hP':r∈P
      · simp [hP']
      · have hrN':r∈N.primeFactors:=(mem_union.mp hrS).resolve_right hP'
        have hrZ:¬r∣Z:=(hr.coprime_iff_not_dvd).mp (hAccept.of_dvd_left (Nat.mem_primeFactors.mp hrN').2.1)
        rw [if_neg hP']
        exact Nat.factorization_eq_zero_of_not_dvd hrZ
    have hpV:=hr.factorization_pos_of_dvd hW.ne' hrW
    change 0<v r W at hpV
    omega
  have hRatio:(sig M:ℚ)/M=(W:ℚ)/N':=by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    have he:sig M*N'=W*M:=by rw [mul_comm (sig M) N'];exact hEq.trans (mul_comm _ _)
    exact_mod_cast he
  refine ⟨M,hM,?_⟩
  unfold Den
  rw [hRatio,den_gcd hN',hAll.gcd_eq_one,Nat.div_one]

theorem arbitrary_prime_grid {m N:ℕ} (hm:0<m) (hN:0<N) (hD:Den m=N)
    (P:Finset ℕ) (hP:∀p∈P,p.Prime):
    ∃a0 T:ℕ→ℕ,(∀p∈P,0<a0 p∧0<T p)∧
      ∀k:ℕ→ℕ,∃m':ℕ,0<m'∧Den m'=N*∏p∈P,p^(a0 p+T p*k p):=by
  obtain ⟨Z,hZ,hEq,hC⟩:=ArbitraryPrimeTower.ledger_of_den hm hD
  exact grid_from_ledger hm hN hZ hEq hC P hP

#print axioms neutral_row_discharge
#print axioms arbitrary_prime_grid
end ArbitraryPrimeGrid
