import RevisitClearedGate
import RevisitOptimalNormalForm
namespace RevisitTightDefect
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- At a minimal one-defect state, the bound depends on the
exact lock rather than the full current row length. For an
arbitrary number of cleared target primes their valuations
are already enforced by that lock. -/
theorem tight_rank {n m Z p:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p)
    (hClear:∀r∈S,v r Z=0):
    ∃M W g:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W≤v p Z∧
      0<g∧g∣v p M+1∧v p W<g*((S.card+1)*(S.card+1).factorial+1):=by
  obtain ⟨M,W,g,hR,hC,hLe,hg,hgL,hGate,hMin⟩:=
    RevisitOneDefectOptimum.min_defect_obstruction hn h hp S hS hClear
  have hW:0<W:=(invariant hn hR).2.1
  obtain ⟨δ,hd,hD,hBound,hQuiet⟩:=
    RevisitClearedGate.cleared_neutral hp (by omega:0<v p M+1) hW hg hgL hGate S hS hC
  have hQ:∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)):=by
    intro r hr
    simpa [add_assoc,add_comm δ 1] using hQuiet r hr
  exact ⟨M,W,g,hR,hC,hLe,hg,hgL,lt_of_lt_of_le (hMin δ hd hD hQ) hBound⟩

/-- Exactly one protected external prime, including 2:
minimal defect has fewer than two units of the lock.
If one unit is affordable, that one canonical step
necessarily reintroduces the protected prime; its deficit
at p decreases by exactly g, leaving the exact two cases
s<g (locked) or g≤s<2g (one potentially transferring move). -/
theorem tight_pair {n m Z p q:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q) (hClear:v q Z=0):
    ∃M W g:ℕ,Reach n M W∧v q W=0∧v p W≤v p Z∧
      0<g∧g∣v p M+1∧v p W<2*g∧
      (g≤v p W→∃V:ℕ,Reach n (M*p^g) V∧v p V+g=v p W∧0<v q V):=by
  let S:Finset ℕ:={q}
  have hS:∀r∈S,r.Prime∧r≠p:=by
    intro r hr
    have he:r=q:=mem_singleton.mp hr
    subst r
    exact ⟨hq,hne.symm⟩
  have hC:∀r∈S,v r Z=0:=by intro r hr;have he:r=q:=mem_singleton.mp hr;simpa [he] using hClear
  obtain ⟨M,W,g,hR,hC',hLe,hg,hgL,hGate,hMin⟩:=
    RevisitOneDefectOptimum.min_defect_obstruction hn h hp S hS hC
  obtain ⟨hM,hW,_,_,_⟩:=invariant hn hR
  have hQ0:v q W=0:=hC' q (mem_singleton_self _)
  obtain ⟨δ,hd,hD,hBound,hQuiet⟩:=RevisitClearedGate.cleared_pair_short hp hq hne
    (by omega:0<v p M+1) hW hg hgL hGate hQ0
  have hQ:∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)):=by
    intro r hr
    have he:r=q:=mem_singleton.mp hr
    subst r
    simpa [add_assoc,add_comm δ 1] using hQuiet
  have hs:=hMin δ hd hD hQ
  refine ⟨M,W,g,hR,hQ0,hLe,hg,hgL,lt_of_lt_of_le hs hBound,?_⟩
  intro hStock
  obtain ⟨R,hR0,hCP,hForm⟩:=RevisitDecision.factor_split hM hp
  let e:=v p M
  have hPay:p^g∣W:=(hp.pow_dvd_iff_le_factorization hW.ne').mpr hStock
  have hLeg:p^g*G p (e+1)∣W*G p (e+1+g):=
    (RevisitLockedGate.move_iff hp (by omega) hgL hGate).mpr ⟨hPay,dvd_refl _⟩
  obtain ⟨V,hLedger⟩:=hLeg
  have hEq:W*G p (e+g+1)=V*p^g*G p (e+1):=by rw [show e+g+1=e+1+g by omega,hLedger];ring
  have hRV:Reach n (M*p^g) V:=Reach.up hR ⟨p,e,g,R,hp,hg,hR0,hCP,hForm,rfl,hgL,hPay,hEq⟩
  have hV:0<V:=(invariant hn hRV).2.1
  have hCap:=RevisitRowInterval.capacity_invariant hp (by omega:0<e+1) hW hV
    (show W*G p (e+1+g)=V*p^g*G p (e+1) by rwa [show e+1+g=e+g+1 by omega])
  have hVq:0<v q V:=by
    by_contra! h
    have h0:v q V=0:=by omega
    have hBal:=RevisitNeutralPeriod.valuation_balance (r:=q) hp hW hV hEq
    rw [hQ0,h0,if_neg hne.symm,zero_add,zero_add,zero_add] at hBal
    change v q (G p (v p M+g+1))=v q (G p (v p M+1)) at hBal
    have hQ':∀r∈S,v r (G p (v p M+g+1))=v r (G p (v p M+1)):=by
      intro r hr
      have he:r=q:=mem_singleton.mp hr
      simpa [he] using hBal
    have hh:=hMin g hg (dvd_refl _) hQ'
    omega
  exact ⟨V,hRV,hCap.symm,hVq⟩

#print axioms tight_rank
#print axioms tight_pair
end RevisitTightDefect
