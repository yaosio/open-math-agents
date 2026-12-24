import RevisitRankNeutral
namespace RevisitDefectRankBound
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- A protected one-defect state's optimum has a rank-only
bound on the remaining valuation, multiplied by a divisor of
the old row length, rather than a product of protected primes. -/
theorem rank_bound {n m Z p:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p)
    (hClear:∀r∈S,v r Z=0):
    ∃M W g B:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W≤v p Z∧
      0<g∧g∣B∧B∣v p M+1∧v p W<B*((S.card+1)*(S.card+1).factorial+1):=by
  obtain ⟨M,W,g,hR,hC,hLe,hg,hgL,hGate,hMin⟩:=
    RevisitOneDefectOptimum.min_defect_obstruction hn h hp S hS hClear
  obtain ⟨B,δ,hB,hGB,hBL,hd,hBδ,hBound,hQuiet⟩:=
    RevisitRankNeutral.rank_neutral hp (by omega:0<v p M+1) hg hgL S hS
  have hQ:∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)):=by
    intro r hr
    simpa [add_assoc,add_comm δ 1] using hQuiet r hr
  have hs:=hMin δ hd (hGB.trans hBδ) hQ
  exact ⟨M,W,g,B,hR,hC,hLe,hg,hGB,hBL,lt_of_lt_of_le hs hBound⟩

/-- With one protected odd prime, the optimum obstruction is
particularly sharp: if the current row supplies no credit to
that prime, remaining stock is strictly less than twice the
lock, so a unit lock leaves at most one unpaid unit. -/
theorem pair_bound {n m Z p q:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (hq:q.Prime) (hq2:q≠2) (hne:p≠q) (hClear:v q Z=0):
    ∃M W g:ℕ,Reach n M W∧v q W=0∧v p W≤v p Z∧
      0<g∧g∣v p M+1∧v p W<2*(v p M+1)∧
      (¬q∣G p (v p M+1)→v p W<2*g):=by
  let S:Finset ℕ:={q}
  have hS:∀r∈S,r.Prime∧r≠p:=by
    intro r hr
    have he:r=q:=mem_singleton.mp hr
    subst r
    exact ⟨hq,hne.symm⟩
  have hC:∀r∈S,v r Z=0:=by intro r hr;have he:r=q:=mem_singleton.mp hr;simpa [he] using hClear
  obtain ⟨M,W,g,hR,hC',hLe,hg,hgL,hGate,hMin⟩:=
    RevisitOneDefectOptimum.min_defect_obstruction hn h hp S hS hC
  obtain ⟨δ,hδ,hD,hBound,hQuiet⟩:=RevisitShortNeutral.short_neutral hp hq hq2 hne (by omega:0<v p M+1) hg hgL
  have hQ:∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)):=by
    intro r hr
    have he:r=q:=mem_singleton.mp hr
    subst r
    simpa [add_assoc,add_comm δ 1] using hQuiet
  have hs:=hMin δ hδ hD hQ
  refine ⟨M,W,g,hR,hC' q (mem_singleton_self _),hLe,hg,hgL,lt_of_lt_of_le hs hBound,?_⟩
  intro hNo
  obtain ⟨j,hj,hgJ,hJ,hN⟩:=RevisitShortNeutral.inactive_short hp hq hne (by omega:0<v p M+1) hg hgL hNo
  have hQuietJ:v q (G p (v p M+1+j))=v q (G p (v p M+1)):=
    (Nat.factorization_eq_zero_of_not_dvd hN).trans (Nat.factorization_eq_zero_of_not_dvd hNo).symm
  have hQJ:∀r∈S,v r (G p (v p M+j+1))=v r (G p (v p M+1)):=by
    intro r hr
    have he:r=q:=mem_singleton.mp hr
    subst r
    simpa [add_assoc,add_comm j 1] using hQuietJ
  exact lt_of_lt_of_le (hMin j hj hgJ hQJ) hJ

#print axioms rank_bound
#print axioms pair_bound
end RevisitDefectRankBound
