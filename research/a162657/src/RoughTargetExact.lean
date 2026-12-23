import RoughTargetPool
namespace RoughTargetExact
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset
open scoped BigOperators
set_option maxHeartbeats 10000000

/-- Pay a bounded profile menu from the existing large squarefree part.
Unlike a one-carrier adjunction, no new prime is left in the denominator.
The old factor u need not be squarefree if its original denominator is u.
All assumptions concerning the receiver are finite divisibility exclusions. -/
theorem rough_given_pool {S F:Finset ℕ} (hS:PrimeSet S) (hF:PrimeSet F)
    {K:ℕ} (hWindow:∀p∈S,∀x:ℕ,∃j:ℕ,0<j ∧ j≤K ∧ QuietAt S p (x+j+1))
    (hFS:Disjoint F S)
    (hPool:∀j:ℕ→ℕ,(∀p∈S,0<j p ∧ j p≤K)→
      ∃r∈F,∀p∈S,v p (r+1)=j p)
    {B:ℕ} (hBS:S.sup id≤B) (hBF:F.sup (fun r=>r+1)≤B)
    (u:ℕ) (hu:0<u) (hDu:Den u=u)
    (hRough:∀q∈u.primeFactors,B<q)
    (hPaid:∀r∈F,r∣sig u)
    (a:ℕ→ℕ)
    (hSafe:∀p∈S,∀e≤a p+v p (sig u)+K,u.Coprime (G p (e+1))) :
      ∃ r∈F, ∃e:ℕ→ℕ,
        (∀p∈S,e p≤a p+v p (sig u)+K) ∧
        0<u*r*PowProd S e ∧ Den (u*r*PowProd S e)=u*PowProd S a ∧
        PowProd S e ≤ PowProd S (fun p=>a p+K)*sig u := by
  classical
  have hNo (q:ℕ) (hq:q.Prime) (hle:q≤B):u.Coprime q:=by
    apply (hq.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hm:q∈u.primeFactors:=Nat.mem_primeFactors.mpr ⟨hq,h,hu.ne'⟩
    exact (not_lt_of_ge hle) (hRough q hm)
  have huS:∀p∈S,u.Coprime p:=fun p hp=>hNo p (hS p hp) ((le_sup (f:=id) hp).trans hBS)
  let x:=fun p=>a p+v p (sig u)
  have hex:∀p:ℕ,∃j:ℕ,p∈S→0<j ∧ j≤K ∧ QuietAt S p (x p+j+1):=by
    intro p
    by_cases hp:p∈S
    · obtain ⟨j,hj,hcap,hquiet⟩:=hWindow p hp (x p)
      exact ⟨j,fun _=>⟨hj,hcap,hquiet⟩⟩
    · exact ⟨0,fun h=>False.elim (hp h)⟩
  choose j hj using hex
  let e:=fun p=>x p+j p
  have hCap:∀p∈S,e p≤a p+v p (sig u)+K:=by
    intro p hp
    have hh:=(hj p hp).2.1
    dsimp [e,x]
    omega
  obtain ⟨r,hrF,hV⟩:=hPool j (fun p hp=>⟨(hj p hp).1,(hj p hp).2.1⟩)
  have hr:=hF r hrF
  have hrS:r∉S:=fun h=>disjoint_left.mp hFS hrF h
  have hrB:r+1≤B:=(le_sup (f:=fun r=>r+1) hrF).trans hBF
  have hur:u.Coprime r:=hNo r hr (by omega)
  let R:=PowProd S e
  have hQuiet:(sig R).Coprime (BaseProd S):=by
    unfold R
    rw [sigma_product hS]
    exact Nat.Coprime.prod_left (fun p hp=>(hj p hp).2.2)
  have huSigR:u.Coprime (sig R):=by
    unfold R
    rw [sigma_product hS]
    exact Nat.Coprime.prod_right (fun p hp=>hSafe p hp (e p) (hCap p hp))
  have hRbound:R≤PowProd S (fun p=>a p+K)*sig u:=by
    have hRD:PowProd S (fun p=>v p (sig u))∣sig u:=by
      apply (Nat.factorization_le_iff_dvd (pow_prod_pos hS _).ne' (sig_pos hu).ne').mp
      intro p
      change v p (PowProd S (fun p=>v p (sig u)))≤v p (sig u)
      rw [powprod_v hS]
      split <;> omega
    calc
      R ≤ PowProd S (fun p=>a p+K+v p (sig u)):=by
        unfold R PowProd
        apply prod_le_prod'
        intro p hp
        apply Nat.pow_le_pow_right (hS p hp).pos
        have hh:=(hj p hp).2.1
        dsimp [e,x]
        omega
      _ = PowProd S (fun p=>a p+K)*PowProd S (fun p=>v p (sig u)):=by
        unfold PowProd
        simp only [pow_add,prod_mul_distrib]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (sig_pos hu) hRD)
  have hMem {p:ℕ} (hp:0<v p (Den u)):p∈u.primeFactors:=by
    rw [hDu] at hp
    change p∈u.factorization.support
    exact Finsupp.mem_support_iff.mpr hp.ne'
  have hOld:∀p,0<v p (Den u)→v p (sig (r^1))=0:=by
    intro p hp
    have hpR:=hRough p (hMem hp)
    rw [pow_one,sigprime hr]
    exact Nat.factorization_eq_zero_of_not_dvd (fun h=>by have hle:=Nat.le_of_dvd (by omega : 0<r+1) h;omega)
  have hQ:∀p,p∈S ∨ 0<v p (Den u)→v p (sig R)=0:=by
    intro p hp
    rcases hp with hp|hp
    · exact factorization_coprime_zero (hS p hp) ((Nat.coprime_prod_right_iff.mp hQuiet) p hp).symm
    · have hpm:=hMem hp
      have hpp:=Nat.prime_of_mem_primeFactors hpm
      have hpd:=Nat.dvd_of_mem_primeFactors hpm
      exact factorization_coprime_zero hpp (huSigR.coprime_dvd_left hpd)
  have hE:∀p∈S,e p=a p+v p (sig u)+v p (sig (r^1)):=by
    intro p hp
    rw [pow_one,sigprime hr,hV p hp]
  obtain ⟨hm,hD⟩:=OneCarrierCore.funded_product hS hu hr hrS hur huS (by simpa using hPaid r hrF) a e hE hOld hQ
  rw [pow_one] at hm hD
  exact ⟨r,hrF,e,hCap,hm,by simpa [hDu] using hD,hRbound⟩

theorem rough_extension {S:Finset ℕ} (hS:PrimeSet S):
    ∃ F:Finset ℕ,PrimeSet F ∧ Disjoint F S ∧
    ∃ B:ℕ,∀u:ℕ,0<u→Den u=u→
      (∀q∈u.primeFactors,B<q)→
      (∀r∈F,r∣sig u)→
      ∀ a:ℕ→ℕ,
      (∀p∈S,∀e≤a p+v p (sig u)+S.card.factorial,
        u.Coprime (G p (e+1)))→
      ∃ r∈F, ∃e:ℕ→ℕ,
        (∀p∈S,e p≤a p+v p (sig u)+S.card.factorial) ∧
        0<u*r*PowProd S e ∧ Den (u*r*PowProd S e)=u*PowProd S a ∧
        PowProd S e ≤ PowProd S (fun p=>a p+S.card.factorial)*sig u := by
  classical
  obtain ⟨F,hF,hFS,hPool⟩:=RoughTargetPool.finite_pool hS (Nat.factorial_pos S.card)
  let B:=max (S.sup id) (F.sup (fun r=>r+1))
  refine ⟨F,hF,hFS,B,?_⟩
  intro u hu hDu hRough hPaid a hSafe
  exact rough_given_pool hS hF (fun p hp x=>OneCarrierWindow.quiet_window hS hp x) hFS hPool (le_max_left _ _) (le_max_right _ _) u hu hDu hRough hPaid a hSafe

#print axioms rough_given_pool
#print axioms rough_extension
end RoughTargetExact
