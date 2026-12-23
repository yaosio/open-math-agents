import CleanRankTwoBank
namespace AtomicRankTwoPaths
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 10000000

/-- Abstract state transitions of the tight rank-two search. A pair is
considered only when neither row is independently paid and the block
is not perfect. Used primes cannot appear again. -/
inductive Accepts (n:ℕ):Finset ℕ→ℕ→Prop
  | done {U Z} (h:n.Coprime Z):Accepts n U Z
  | single {U:Finset ℕ} {Z p a Z':ℕ} (hp:p.Prime) (hNew:p∉U) (ha:0<a)
      (hPay:p^a∣Z) (hEq:Z'*p^a=Z*G p (a+1)) (hTail:Accepts n (insert p U) Z'):Accepts n U Z
  | pair {U:Finset ℕ} {Z p r a b Z':ℕ} (hp:p.Prime) (hr:r.Prime) (hne:p≠r) (hNew:p∉U) (hNewR:r∉U)
      (ha:0<a) (hb:0<b) (hP:¬p^a∣Z) (hR:¬r^b∣Z) (hNon:G p (a+1)*G r (b+1)≠2*(p^a*r^b))
      (hEq:Z'*(p^a*r^b)=Z*(G p (a+1)*G r (b+1))) (hTail:Accepts n (insert r (insert p U)) Z'):Accepts n U Z

theorem split_pair {n Z Z' p r a b:ℕ} {U:Finset ℕ} (hZ:0<Z) (hp:p.Prime) (hr:r.Prime) (hne:p≠r)
    (hpU:p∉U) (hrU:r∉U) (ha:0<a) (hb:0<b) (hPay:Den (p^a*r^b)∣Z)
    (hP:p^a∣Z) (hEq:Z'*(p^a*r^b)=Z*(G p (a+1)*G r (b+1))) (hTail:Accepts n (insert r (insert p U)) Z'):
    Accepts n U Z := by
  let W:=Z*G p (a+1)/p^a
  obtain ⟨hW,hR⟩:=AtomicRankTwoSearch.split_paid hZ hp hr hne hPay hP
  have hEqR:Z'*r^b=W*G r (b+1):=by
    apply Nat.eq_of_mul_eq_mul_right (show 0<p^a from pow_pos hp.pos _)
    calc
      _=Z'*(p^a*r^b):=by ring
      _=Z*(G p (a+1)*G r (b+1)):=hEq
      _=(W*p^a)*G r (b+1):=by rw [hW];ring
      _=_:=by ring
  exact Accepts.single hp hpU ha hP hW (Accepts.single hr (by simp [hne.symm,hrU]) hb hR hEqR hTail)

/-- Any nonperfect paid block of rank ≤2 may be appended in the atomic
normal form: one singleton, two singleton steps, or one coupled pair. -/
theorem append_block {n Z Z' H:ℕ} {U:Finset ℕ} (hZ:0<Z) (hH:1<H) (hCard:H.primeFactors.card≤2)
    (hDisj:Disjoint U H.primeFactors) (hNon:sig H≠2*H) (hEq:Z'*H=Z*sig H)
    (hTail:Accepts n (U∪H.primeFactors) Z'):Accepts n U Z := by
  classical
  have hHp:0<H:=by omega
  have hD:H∣Z*sig H:=by rw [←hEq];exact dvd_mul_left _ _
  have hPaid:Den H∣Z:=(ResidualPoweredCoupon.paid_iff hHp hZ).mpr hD
  have hPos:0<H.primeFactors.card:=by
    apply card_pos.mpr
    apply nonempty_iff_ne_empty.mpr
    intro h
    rcases Nat.primeFactors_eq_empty.mp h with h|h <;> omega
  by_cases hOne:H.primeFactors.card=1
  · obtain ⟨p,hP⟩:=card_eq_one.mp hOne
    have hpM:p∈H.primeFactors:=by rw [hP];simp
    have hp:p.Prime:=(Nat.mem_primeFactors.mp hpM).1
    have hpU:p∉U:=fun h=>(disjoint_left.mp hDisj h) hpM
    let a:=v p H
    have ha:0<a:=hp.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp hpM).2.1
    have hForm:H=p^a:=by have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne';rw [hP,prod_singleton] at hh;exact hh
    rw [hForm,OneCarrierDonor.den_prime_pow hp] at hPaid
    rw [hForm,gpow hp] at hEq
    rw [hP,union_comm,singleton_union] at hTail
    exact Accepts.single hp hpU ha hPaid hEq hTail
  · have hTwo:H.primeFactors.card=2:=by omega
    obtain ⟨p,r,hne,hP⟩:=card_eq_two.mp hTwo
    have hpM:p∈H.primeFactors:=by rw [hP];simp
    have hrM:r∈H.primeFactors:=by rw [hP];simp
    have hp:p.Prime:=(Nat.mem_primeFactors.mp hpM).1
    have hr:r.Prime:=(Nat.mem_primeFactors.mp hrM).1
    have hpU:p∉U:=fun h=>(disjoint_left.mp hDisj h) hpM
    have hrU:r∉U:=fun h=>(disjoint_left.mp hDisj h) hrM
    let a:=v p H
    let b:=v r H
    have ha:0<a:=hp.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp hpM).2.1
    have hb:0<b:=hr.factorization_pos_of_dvd hHp.ne' (Nat.mem_primeFactors.mp hrM).2.1
    have hForm:H=p^a*r^b:=by have hh:=Nat.prod_primeFactors_pow_factorization hHp.ne';rw [hP,prod_pair hne] at hh;exact hh
    have hC:(p^a).Coprime (r^b):=((Nat.coprime_primes hp hr).mpr hne).pow _ _
    rw [hForm] at hPaid
    rw [hForm,sigmul hC,gpow hp,gpow hr] at hEq hNon
    have hU:U∪H.primeFactors=insert r (insert p U):=by rw [hP];ext x;simp [or_left_comm]
    rw [hU] at hTail
    by_cases hPayP:p^a∣Z
    · exact split_pair hZ hp hr hne hpU hrU ha hb hPaid hPayP hEq hTail
    · by_cases hPayR:r^b∣Z
      · have hEq':Z'*(r^b*p^a)=Z*(G r (b+1)*G p (a+1)):=by
          calc
            _=Z'*(p^a*r^b):=by ring
            _=Z*(G p (a+1)*G r (b+1)):=hEq
            _=_:=by ring
        exact split_pair (p:=r) (r:=p) (a:=b) (b:=a) hZ hr hp hne.symm hrU hpU hb ha (by rwa [mul_comm]) hPayR hEq' (by rwa [insert_comm])
      · exact Accepts.pair hp hr hne hpU hrU ha hb hPayP hPayR hNon hEq hTail

/-- Every paid clean bank whose final residual is coprime to n admits
an atomic accepting path. The coprime stock condition is preserved from
one block to the next. -/
theorem accepts_ordered {n T:ℕ} (hB:CleanRankTwoBank.Bank T):
    ∀ {U:Finset ℕ} {Z:ℕ},0<Z→Disjoint U T.primeFactors→Den T∣Z→n.Coprime (Z*sig T/T)→Accepts n U Z := by
  induction hB with
  | empty =>
    intro U Z hZ hDisj hPay hFinal
    exact Accepts.done (by simpa [sig] using hFinal)
  | @first H T hH hCard hT hC hQuiet hNon ih =>
    intro U Z hZ hDisj hPay hFinal
    have hHp:0<H:=by omega
    have hTp:=CleanRankTwoBank.positive hT
    have hPaidH:=SCCRankBound.first_paid_block hZ hHp hTp hC hQuiet hPay
    have hD:H∣Z*sig H:=(ResidualPoweredCoupon.paid_iff hHp hZ).mp hPaidH
    let Z':=Z*sig H/H
    have hEq:Z'*H=Z*sig H:=Nat.div_mul_cancel hD
    have hZ':0<Z':=lt_trans hZ (CyclicBlockWalk.step_strict hZ hH hEq)
    have hTailPay:Den T∣Z':=(ResidualPoweredCoupon.append_iff hZ hHp hTp hC hPaidH).mp hPay
    have hSupport:(H*T).primeFactors=H.primeFactors∪T.primeFactors:=Nat.primeFactors_mul hHp.ne' hTp.ne'
    rw [hSupport] at hDisj
    have hDU:Disjoint U H.primeFactors:=hDisj.mono_right subset_union_left
    have hDT:Disjoint U T.primeFactors:=hDisj.mono_right subset_union_right
    have hDT':Disjoint (U∪H.primeFactors) T.primeFactors:=disjoint_union_left.mpr ⟨hDT,hC.disjoint_primeFactors⟩
    have hPaidAll:H*T∣Z*sig (H*T):=(ResidualPoweredCoupon.paid_iff (Nat.mul_pos hHp hTp) hZ).mp hPay
    have hPaidTail:T∣Z'*sig T:=(ResidualPoweredCoupon.paid_iff hTp hZ').mp hTailPay
    have hEqAll:(Z*sig (H*T)/(H*T))*(H*T)=Z*sig (H*T):=Nat.div_mul_cancel hPaidAll
    have hEqTail:(Z'*sig T/T)*T=Z'*sig T:=Nat.div_mul_cancel hPaidTail
    have hFinalEq:Z'*sig T/T=Z*sig (H*T)/(H*T):=by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hHp hTp)
      rw [hEqAll,sigmul hC]
      calc
        _=((Z'*sig T/T)*T)*H:=by ring
        _=(Z'*sig T)*H:=by rw [hEqTail]
        _=(Z'*H)*sig T:=by ring
        _=_:=by rw [hEq];ring
    have hFinal':n.Coprime (Z'*sig T/T):=by rw [hFinalEq];exact hFinal
    exact append_block hZ hH hCard hDU hNon hEq (ih hZ' hDT' hTailPay hFinal')

/-- No accepting atomic path implies no exact rank-two SCC witness,
including arbitrary binary exponents and redundant pair payments. -/
theorem complete {n m:ℕ} (hn:0<n) (hB:SCCRankBound.Bank 2 m) (hD:Den m=n):Accepts n ∅ n := by
  obtain ⟨R,hR,hClean,hDen⟩:=CleanRankTwoBank.clean_witness hB hD
  have hPay:Den R∣n:=by rw [hDen]
  have hPaid:R∣n*sig R:=(ResidualPoweredCoupon.paid_iff hR hn).mp hPay
  let Z:=n*sig R/R
  have hEq:Z*R=n*sig R:=Nat.div_mul_cancel hPaid
  have hZ:0<Z:=by
    by_contra hh
    have h0:Z=0:=Nat.eq_zero_of_not_pos hh
    rw [h0,zero_mul] at hEq
    exact (Nat.mul_pos hn (sig_pos hR)).ne' hEq.symm
  have hFinal:n.Coprime Z:=(ExactResidualWitness.exact_iff hn hR hZ hEq.symm).mp hDen
  exact accepts_ordered hClean hn (by simp) hPay hFinal

#print axioms append_block
#print axioms accepts_ordered
#print axioms complete
end AtomicRankTwoPaths
