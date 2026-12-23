import AcyclicCertificate
namespace AcyclicOrder
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset AcyclicCertificate
open scoped BigOperators
set_option maxHeartbeats 9000000

/-- A topologically ordered row list with the exact denominator ledger
induces a valid completion path. The state retains numerator stock and
the no-backward condition from every already processed prime. -/
theorem completion_from_rows (n:ℕ) (e:ℕ→ℕ) (L:List ℕ) (U:Finset ℕ) (C:ℕ)
    (hC:0<C) (hND:L.Nodup) (hDis:Disjoint U L.toFinset)
    (hPrime:∀p∈L,p.Prime ∧ 0<e p)
    (hPair:L.Pairwise (fun q p=>¬q∣G p (e p+1)))
    (hOld:∀q∈U,∀p∈L,¬q∣G p (e p+1))
    (hTarget:n.primeFactors⊆U∪L.toFinset)
    (hLedger:∀p∈L,v p n=e p-(v p C+∑q∈L.toFinset,v p (G q (e q+1)))):
    Completion n U C := by
  classical
  induction L generalizing U C with
  | nil =>
    apply Completion.done
    simpa using hTarget
  | cons p L ih =>
    obtain ⟨hpL,hNDL⟩:=List.nodup_cons.mp hND
    obtain ⟨hPB,hPairL⟩:=List.pairwise_cons.mp hPair
    have hp:=hPrime p (by simp)
    have hpU:p∉U:=fun h=>disjoint_left.mp hDis h (by simp)
    have hpF:p∉L.toFinset:=by simpa using hpL
    have hSelf:v p (G p (e p+1))=0:=Nat.factorization_eq_zero_of_not_dvd (own_not_dvd hp.1.one_lt (by omega))
    have hZero:(∑q∈L.toFinset,v p (G q (e q+1)))=0:=by
      apply sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd (hPB q (by simpa using hq))
    have hpEq:=hLedger p (by simp)
    rw [List.toFinset_cons,sum_insert hpF,hSelf,zero_add,hZero,add_zero] at hpEq
    have hStep:StepOK n C U p (e p):=by
      refine ⟨hp.1,hp.2,hpU,?_,fun q hq=>hOld q hq p (by simp)⟩
      split <;> omega
    apply Completion.step hStep
    have hG:0<G p (e p+1):=Gpos _ _ (by omega)
    apply ih (insert p U) (C*G p (e p+1)) (Nat.mul_pos hC hG) hNDL
    · apply disjoint_left.mpr
      intro q hq hqL
      rcases mem_insert.mp hq with rfl|hq
      · exact hpF hqL
      · exact disjoint_left.mp hDis hq (by simpa [List.toFinset_cons] using mem_insert_of_mem hqL)
    · intro q hq
      exact hPrime q (List.mem_cons_of_mem _ hq)
    · exact hPairL
    · intro q hq r hr
      rcases mem_insert.mp hq with rfl|hq
      · exact hPB r hr
      · exact hOld q hq r (List.mem_cons_of_mem _ hr)
    · intro q hq
      have hh:=hTarget hq
      simp only [mem_union,List.toFinset_cons,mem_insert] at hh ⊢
      tauto
    · intro q hq
      have hh:=hLedger q (List.mem_cons_of_mem _ hq)
      rw [List.toFinset_cons,sum_insert hpF] at hh
      rw [v_mul hC hG]
      omega

/-- Any witness admitting a topological ordering of its prime-power
rows yields a completion path from empty numerator stock. -/
theorem completion_of_witness {n m:ℕ} (hm:0<m) (hD:Den m=n)
    (L:List ℕ) (hND:L.Nodup) (hSet:L.toFinset=m.primeFactors)
    (hPair:L.Pairwise (fun q p=>¬q∣G p (m.factorization p+1))):
    Completion n ∅ 1 := by
  classical
  have hS:PrimeSet m.primeFactors:=fun p hp=>Nat.prime_of_mem_primeFactors hp
  have hProd:PowProd m.primeFactors m.factorization=m:=(Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hSig:sig m=∏q∈m.primeFactors,G q (m.factorization q+1):=by
    have hh:=congrArg sig hProd
    rw [sigma_product hS] at hh
    exact hh.symm
  apply completion_from_rows n m.factorization L ∅ 1 (by decide) hND (by simp)
  · intro p hp
    have hpS:p∈m.primeFactors:=hSet ▸ (List.mem_toFinset.mpr hp)
    refine ⟨hS p hpS,?_⟩
    change p∈m.factorization.support at hpS
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpS)
  · exact hPair
  · simp
  · simp only [empty_union,hSet]
    intro p hp
    change p∈n.factorization.support at hp
    have hp0:0<v p n:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    rw [←hD,den_v hm (sig_pos hm)] at hp0
    change p∈m.factorization.support
    apply Finsupp.mem_support_iff.mpr
    change v p m≠0
    omega
  · intro p hp
    rw [←hD,den_v hm (sig_pos hm),hSig]
    change m.factorization p-(∏q∈m.primeFactors,G q (m.factorization q+1)).factorization p=
      m.factorization p-(v p 1+∑q∈L.toFinset,v p (G q (m.factorization q+1)))
    rw [Nat.factorization_prod_apply (fun q hq=>(Gpos _ _ (by omega)).ne'),hSet]
    simp [v]

theorem cycle_required_90 {m:ℕ} (hm:0<m) (hD:Den m=90)
    (L:List ℕ) (hND:L.Nodup) (hSet:L.toFinset=m.primeFactors):
    ¬L.Pairwise (fun q p=>¬q∣G p (m.factorization p+1)) := by
  intro h
  exact no_acyclic_completion_90 (completion_of_witness hm hD L hND hSet h)

theorem cycle_required_210 {m:ℕ} (hm:0<m) (hD:Den m=210)
    (L:List ℕ) (hND:L.Nodup) (hSet:L.toFinset=m.primeFactors):
    ¬L.Pairwise (fun q p=>¬q∣G p (m.factorization p+1)) := by
  intro h
  exact no_acyclic_completion_210 (completion_of_witness hm hD L hND hSet h)

#print axioms completion_of_witness
#print axioms cycle_required_90
#print axioms cycle_required_210
end AcyclicOrder
