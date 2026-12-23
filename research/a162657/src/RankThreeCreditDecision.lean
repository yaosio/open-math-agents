import RankThreeDecision
namespace RankThreeCreditDecision
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid CyclicRankBound RankThreeBlockSize RankThreeFiniteSCC
set_option maxHeartbeats 9000000

/-- Removing a perfect binary block preserves all credits at odd
primes outside the original witness. -/
theorem remove_credit {p C U:ℕ} (hp:p.Prime) (hp2:p≠2) (hC:0<C) (hU:0<U)
    (hCU:C.Coprime U) (hCp:C.Coprime p) (hPerf:sig C=2*C):
    v p (sig (C*U))=v p (sig U):=by
  have h0:v p C=0:=factorization_coprime_zero hp hCp.symm
  have h2:v p 2=0:=Nat.factorization_eq_zero_of_not_dvd (fun hd=>hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))
  rw [sigmul hCU,v_mul (sig_pos hC) (sig_pos hU),hPerf,v_mul (by decide :0<(2:ℕ)) hC,h0,h2]
  simp

/-- Rank-three witness normalization preserves exact p-credit, not
only denominator. Thus searching charge-divergent witnesses in this
class is complete within the same explicit bound for every odd p. -/
theorem bounded_credit {n m p:ℕ} (hn:0<n) (hp:p.Prime) (hp2:p≠2)
    (hB:SCCRankBound.Bank 3 m) (hDen:Den m=n) (hMp:m.Coprime p):
    ∃m':ℕ,0<m'∧m'≤witnessCap n∧SCCRankBound.Bank 3 m'∧Den m'=n∧
      m'.Coprime p∧v p (sig m')=v p (sig m):=by
  have hCapPos:0<blockCap (residualCap n 3):=blockCap_pos (residualCap_pos hn)
  have hStart:CyclicBlockWalk.Walk n 3 1 n 0:=CyclicBlockWalk.Walk.start
  have hPay:Den m∣n:=by rw [hDen]
  rcases size_or_remove hn hB hStart (Nat.coprime_one_left m) hPay with hBound|⟨C,U,hC,hC2,hUB,hCU,hUodd,hForm,hPerf⟩
  · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<3) hB hDen
    exact ⟨m,SCCRankBound.positive hB,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hB,hDen,hMp,rfl⟩
  · have hUp:=SCCRankBound.positive hUB
    have hEq:Den (C*U)=Den U:=RankTwoBinaryTrim.remove_perfect (by omega) hUp hCU hUodd hPerf
    have hDenU:Den U=n:=by rw [←hEq,←hForm];exact hDen
    have hPayU:Den U∣n:=by rw [hDenU]
    have hCp:C.Coprime p:=hMp.of_dvd_left (by rw [hForm];exact dvd_mul_right _ _)
    have hUpC:U.Coprime p:=hMp.of_dvd_left (by rw [hForm];exact dvd_mul_left _ _)
    have hCredit:v p (sig U)=v p (sig m):=by
      rw [hForm]
      exact (remove_credit hp hp2 (by omega) hUp hCU hCp hPerf).symm
    rcases size_or_remove hn hUB hStart (Nat.coprime_one_left U) hPayU with hBound|⟨C',U',hC',hC'2,hUB',hCU',hUodd',hForm',hPerf'⟩
    · have hRank:=SCCRankBound.denominator_rank_bound hn (by decide :0<3) hUB hDenU
      exact ⟨U,hUp,hBound.trans (Nat.pow_le_pow_right hCapPos hRank),hUB,hDenU,hUpC,hCredit⟩
    · have hDiv:2∣U:=by rw [hForm'];exact dvd_mul_of_dvd_left hC'2 _
      exact False.elim ((Nat.prime_two.coprime_iff_not_dvd.mp hUodd.symm) hDiv)

def credited (n p d c:ℕ):Bool:=
  (List.range (witnessCap n+1)).any (fun m=>
    decide (0<m∧Den m=n∧m.Coprime p∧v p (sig m)%d=c) && BankDecision.bankDecide 3 m)

theorem credited_iff {n p d c:ℕ} (hn:0<n) (hp:p.Prime) (hp2:p≠2):
    credited n p d c=true ↔
      ∃m:ℕ,0<m∧SCCRankBound.Bank 3 m∧Den m=n∧m.Coprime p∧v p (sig m)%d=c:=by
  unfold credited
  rw [List.any_eq_true]
  constructor
  · rintro ⟨m,_,h⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨m,h.1.1,(BankDecision.bankDecide_iff 3 m).mp h.2,h.1.2⟩
  · rintro ⟨m,hm,hB,hDen,hCp,hCred⟩
    obtain ⟨m',hm',hBound,hB',hDen',hCp',hEq⟩:=bounded_credit hn hp hp2 hB hDen hCp
    refine ⟨m',List.mem_range.mpr (by omega),?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hm',hDen',hCp',by rw [hEq,hCred]⟩,(BankDecision.bankDecide_iff 3 m').mpr hB'⟩

#print axioms bounded_credit
#print axioms credited_iff
end RankThreeCreditDecision
