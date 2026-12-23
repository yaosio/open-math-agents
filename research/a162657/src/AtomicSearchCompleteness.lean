import AtomicRankTwoPaths
namespace AtomicSearchCompleteness
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid AtomicRankTwoPaths
set_option maxHeartbeats 10000000

theorem prime_preserved {t p a Z Z':ℕ} (ht:t.Prime) (hp:p.Prime) (hne:t≠p) (hD:t∣Z)
    (hEq:Z'*p^a=Z*G p (a+1)):t∣Z':=by
  have hh:t∣Z'*p^a:=by rw [hEq];exact dvd_mul_of_dvd_left hD _
  exact (ht.dvd_mul.mp hh).resolve_right (fun h=>hne ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h)))

theorem dead_used {n U Z t} (ht:t.Prime) (hN:t∣n) (hU:t∈U) (hD:t∣Z):¬Accepts n U Z := by
  intro hA
  induction hA with
  | done hC=>
    have hg:=Nat.dvd_gcd hN hD
    rw [hC.gcd_eq_one] at hg
    exact ht.not_dvd_one hg
  | @single U Z p a Z' hp hNew ha hPay hEq hTail ih=>
    have hne:t≠p:=fun h=>hNew (h▸hU)
    exact ih (mem_insert_of_mem hU) (prime_preserved ht hp hne hD hEq)
  | @pair U Z p r a b Z' hp hr hne hpU hrU ha hb hP hR hNon hEq hTail ih=>
    have htp:t≠p:=fun h=>hpU (h▸hU)
    have htr:t≠r:=fun h=>hrU (h▸hU)
    have hh:t∣Z'*(p^a*r^b):=by rw [hEq];exact dvd_mul_of_dvd_left hD _
    have hNpair:¬t∣p^a*r^b:=by
      rw [ht.dvd_mul]
      exact fun h=>h.elim (fun h=>htp ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h))) (fun h=>htr ((Nat.prime_dvd_prime_iff_eq ht hr).mp (ht.dvd_of_dvd_pow h)))
    exact ih (mem_insert_of_mem (mem_insert_of_mem hU)) ((ht.dvd_mul.mp hh).resolve_right hNpair)

/-- Every atomic pair belongs to the enumerated candidate set: a stock
prime is required and both exponents obey the effective-stock bounds. -/
theorem pair_candidate {Z Z' p r a b:ℕ} (hZ:0<Z) (hp:p.Prime) (hr:r.Prime) (hne:p≠r) (ha:0<a) (hb:0<b)
    (hNon:G p (a+1)*G r (b+1)≠2*(p^a*r^b)) (hEq:Z'*(p^a*r^b)=Z*(G p (a+1)*G r (b+1))):
    (p∣Z∨r∣Z)∧p^(a-v p Z)≤4*(r^(v r Z))^3*p^(v p Z+1)∧r^(b-v r Z)≤4*(p^(v p Z))^3*r^(v r Z+1) := by
  have hH:1<p^a*r^b:=by
    have hpA:1<p^a:=one_lt_pow₀ hp.one_lt ha.ne'
    exact hpA.trans_le (Nat.le_mul_of_pos_right _ (pow_pos hr.pos _))
  have hC:(p^a).Coprime (r^b):=((Nat.coprime_primes hp hr).mpr hne).pow _ _
  have hSig:sig (p^a*r^b)=G p (a+1)*G r (b+1):=by rw [sigmul hC,gpow hp,gpow hr]
  have hPaid:Den (p^a*r^b)∣Z:=(ResidualPoweredCoupon.paid_iff (by omega) hZ).mpr (by rw [hSig,←hEq];exact dvd_mul_left _ _)
  have hPf:(p^a*r^b).primeFactors={p,r}:=by
    rw [Nat.primeFactors_mul (pow_pos hp.pos _).ne' (pow_pos hr.pos _).ne',Nat.primeFactors_pow _ ha.ne',Nat.primeFactors_pow _ hb.ne',hp.primeFactors,hr.primeFactors]
    simp
  have hCard:(p^a*r^b).primeFactors.card≤2:=by rw [hPf];exact card_le_two
  have hAnchor:p∣Z∨r∣Z:=by
    rcases StockPrimeNecessary.stock_prime_or_perfect hZ hH hCard hPaid with ⟨t,htZ,htH⟩|⟨_,hPerfect⟩
    · have ht: t∣Z:=(Nat.mem_primeFactors.mp htZ).2.1
      rw [hPf] at htH
      rcases mem_insert.mp htH with h|h
      · subst t;exact Or.inl ht
      · have hh:t=r:=mem_singleton.mp h;subst t;exact Or.inr ht
    · exact False.elim (hNon (hSig.symm.trans hPerfect))
  have hNoPerfect {x y u w:ℕ} (hx:x.Prime) (hy:y.Prime) (hpEq:x=2) (hbEq:w=1) (hyEq:y=2^(u+1)-1):
      G x (u+1)*G y (w+1)=2*(x^u*y^w):=by
    rw [hpEq,hbEq,pow_one]
    have hG:G 2 (u+1)=y:=by rw [hyEq];simpa using G_sub_one 2 (u+1) (by decide)
    have hG2:G y 2=y+1:=by simp [G,sum_range_succ,add_comm]
    rw [show 1+1=2 by decide,hG,hG2]
    have hh:y+1=2^(u+1):=by
      rw [hyEq]
      have hPos:0<2^(u+1):=by positivity
      omega
    rw [hh,pow_succ];ring
  refine ⟨hAnchor,?_,?_⟩
  · rcases RankTwoExponentBudget.excess_bound hZ hp hr hne hb hPaid with h|⟨h1,h2,h3⟩
    · exact h
    · exact False.elim (hNon (hNoPerfect hp hr h1 h2 h3))
  · have hPaid':Den (r^b*p^a)∣Z:=by rwa [mul_comm]
    rcases RankTwoExponentBudget.excess_bound hZ hr hp hne.symm ha hPaid' with h|⟨h1,h2,h3⟩
    · exact h
    · apply False.elim (hNon ?_)
      rw [mul_comm (G p (a+1)),mul_comm (p^a)]
      exact hNoPerfect hr hp h1 h2 h3

/-- Target-singleton pruning for the atomic rank-two search. -/
theorem singleton_full_cost {n Z Z' p a:ℕ} {U:Finset ℕ} (hZ:0<Z) (hp:p.Prime) (hN:p∣n)
    (ha:0<a) (hEq:Z'*p^a=Z*G p (a+1)) (hTail:Accepts n (insert p U) Z'):a=v p Z := by
  have hZ':0<Z':=lt_trans hZ (MixedPoweredPathBound.step_strict hp.pos ha hZ hEq)
  have hNo:¬p∣Z':=fun h=>(dead_used hp hN (mem_insert_self _ _) h) hTail
  have hV:=congrArg (v p) hEq
  rw [v_mul hZ' (pow_pos hp.pos _),v_mul hZ (Gpos _ _ (by omega)),v_qpow hp,if_pos rfl]
    at hV
  have h0:v p Z'=0:=Nat.factorization_eq_zero_of_not_dvd hNo
  have hOwn:v p (G p (a+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.one_lt (by omega))
  rw [h0,hOwn,zero_add,add_zero] at hV
  exact hV

/-- Failure with fewer used primes implies failure with any superset.
This justifies independent antichain-dominance replay of the search. -/
theorem accepts_subset {n V Z} (hA:Accepts n V Z):∀ U⊆V,Accepts n U Z := by
  induction hA with
  | done hC=>intro U hSub;exact Accepts.done hC
  | @single V Z p a Z' hp hNew ha hPay hEq hTail ih=>
    intro U hSub
    exact Accepts.single hp (fun h=>hNew (hSub h)) ha hPay hEq (ih _ (insert_subset_insert _ hSub))
  | @pair V Z p r a b Z' hp hr hne hpV hrV ha hb hP hR hNon hEq hTail ih=>
    intro U hSub
    exact Accepts.pair hp hr hne (fun h=>hpV (hSub h)) (fun h=>hrV (hSub h)) ha hb hP hR hNon hEq (ih _ (insert_subset_insert _ (insert_subset_insert _ hSub)))

#print axioms singleton_full_cost
#print axioms accepts_subset
#print axioms dead_used
#print axioms pair_candidate
end AtomicSearchCompleteness
