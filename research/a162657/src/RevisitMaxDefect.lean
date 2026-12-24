import RevisitTightDefect
namespace RevisitMaxDefect
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

theorem row_jump {n m Z p g d:ℕ} (hn:0<n) (h:Reach n m Z) (hp:p.Prime)
    (hd:0<d) (hgL:g∣v p m+1) (hGate:∀j:ℕ,G p (v p m+1)∣Z*G p j↔g∣j)
    (hgD:g∣d) (hStock:d≤v p Z):
    ∃W:ℕ,Reach n (m*p^d) W∧Z<W∧v p W+d=v p Z∧
      (∀r:ℕ,r≠p→v r W+v r (G p (v p m+1))=v r Z+v r (G p (v p m+d+1))):=by
  obtain ⟨hm,hZ,_,_,_⟩:=invariant hn h
  obtain ⟨R,hR,hCP,hmForm⟩:=RevisitDecision.factor_split hm hp
  let e:=v p m
  have hPay:p^d∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr hStock
  have hLeg:p^d*G p (e+1)∣Z*G p (e+1+d):=
    (RevisitLockedGate.move_iff hp (by omega) hgL hGate).mpr ⟨hPay,hgD⟩
  obtain ⟨W,hW⟩:=hLeg
  have hEq:Z*G p (e+d+1)=W*p^d*G p (e+1):=by rw [show e+d+1=e+1+d by omega,hW];ring
  have hL:=RevisitPaidTransition.stock_increase hp.two_le hd hZ hEq
  have hW0:0<W:=hZ.trans hL
  have hPath:=RevisitMinimalDecomposition.decompose hp d hZ hPay hEq
  have hReach:=RevisitOneDefectOptimum.forward_path hp hPath hR hCP (hmForm ▸ h)
  have hForm:m*p^d=p^(e+d)*R:=by rw [hmForm,pow_add];ring
  have hCap:=RevisitRowInterval.capacity_invariant hp (by omega:0<e+1) hZ hW0
    (show Z*G p (e+1+d)=W*p^d*G p (e+1) by rwa [show e+1+d=e+d+1 by omega])
  refine ⟨W,hForm.symm ▸ hReach,hL,hCap.symm,?_⟩
  intro r hr
  have hh:=RevisitNeutralPeriod.valuation_balance (r:=r) hp hZ hW0 hEq
  rw [if_neg hr,add_zero] at hh
  exact hh.symm

def OneClear (p q Z:ℕ):Prop:=v p Z=0∨v q Z=0

/-- A maximum-stock one-defect state for a pair has nonzero
residue modulo its lock. A full payment would either finish
or transfer the only defect, both at strictly higher stock.
Even a neutral short payment is impossible. -/
theorem maximal_defect_at {n M W p q:ℕ} (hn:0<n) (h:Reach n M W)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hQ:v q W=0) (hP:0<v p W)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p q Z→Z≤W):
    ∃g:ℕ,0<g∧g∣v p M+1∧(∀j:ℕ,G p (v p M+1)∣W*G p j↔g∣j)∧
      1<g∧¬g∣v p W∧v p W<2*g:=by
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=W) hp (by omega:0<v p M+1)
  have hNot:¬g∣v p W:=by
    intro hD
    obtain ⟨V,hR,hGrow,hCap,hOther⟩:=row_jump hn h hp hP hgL hGate hD (le_rfl : v p W≤v p W)
    have hZero:v p V=0:=by omega
    have hBound:=hMax _ V hR (Or.inl hZero)
    omega
  have hG:1<g:=by
    by_contra! h
    have he:g=1:=by omega
    exact hNot (he ▸ one_dvd _)
  have hW:0<W:=(invariant hn h).2.1
  obtain ⟨δ,hd,hD,hBound,hQuiet⟩:=RevisitClearedGate.cleared_pair_short hp hq hne
    (by omega:0<v p M+1) hW hg hgL hGate hQ
  have hDef:v p W<δ:=by
    by_contra! hs
    obtain ⟨V,hR,hGrow,hCap,hOther⟩:=row_jump hn h hp hd hgL hGate hD hs
    have hQ':v q (G p (v p M+δ+1))=v q (G p (v p M+1)):=by
      simpa [add_assoc,add_comm δ 1] using hQuiet
    have hh:=hOther q hne.symm
    rw [hQ,hQ',zero_add] at hh
    have hZero:v q V=0:=by omega
    have hBound:=hMax _ V hR (Or.inr hZero)
    omega
  exact ⟨g,hg,hgL,hGate,hG,hNot,hDef.trans_le hBound⟩

/-- Any failure of pair acceptance, provided some one-defect
state is reachable, has a maximum-stock one-defect obstruction
of the precise form above for one of its two target primes. -/
theorem pair_failure_witness {n p q m Z:ℕ} (hn:0<n) (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (h:Reach n m Z) (hClear:OneClear p q Z)
    (hFail:∀m Z:ℕ,Reach n m Z→¬(v p Z=0∧v q Z=0)):
    ∃M W r t g:ℕ,Reach n M W∧((r=p∧t=q)∨(r=q∧t=p))∧
      v t W=0∧0<v r W∧1<g∧g∣v r M+1∧¬g∣v r W∧v r W<2*g∧
      (∀j:ℕ,G r (v r M+1)∣W*G r j↔g∣j)∧
      (∀m Z:ℕ,Reach n m Z→OneClear r t Z→Z≤W):=by
  classical
  let P (W:ℕ):Prop:=∃M:ℕ,Reach n M W∧OneClear p q W
  have hZ:Z≤4*n^2:=(invariant hn h).2.2.2.1
  let W:=Nat.findGreatest P (4*n^2)
  obtain ⟨M,hR,hC⟩:=Nat.findGreatest_spec hZ (show P Z from ⟨m,h,hClear⟩)
  have hMax:∀m Z:ℕ,Reach n m Z→OneClear p q Z→Z≤W:=by
    intro M' Z' hR' hC'
    exact Nat.le_findGreatest (invariant hn hR').2.2.2.1 (show P Z' from ⟨M',hR',hC'⟩)
  rcases hC with hP0|hQ0
  · have hQ:0<v q W:=by by_contra! hh;exact hFail M W hR ⟨hP0,by omega⟩
    have hMax':∀m Z:ℕ,Reach n m Z→OneClear q p Z→Z≤W:=by
      intro M' Z' hR' hC'
      exact hMax M' Z' hR' hC'.symm
    obtain ⟨g,hg,hgL,hGate,hg2,hNot,hBound⟩:=maximal_defect_at hn hR hq hp hne.symm hP0 hQ hMax'
    exact ⟨M,W,q,p,g,hR,Or.inr ⟨rfl,rfl⟩,hP0,hQ,hg2,hgL,hNot,hBound,hGate,hMax'⟩
  · have hP:0<v p W:=by by_contra! hh;exact hFail M W hR ⟨by omega,hQ0⟩
    obtain ⟨g,hg,hgL,hGate,hg2,hNot,hBound⟩:=maximal_defect_at hn hR hp hq hne hQ0 hP hMax
    exact ⟨M,W,p,q,g,hR,Or.inl ⟨rfl,rfl⟩,hQ0,hP,hg2,hgL,hNot,hBound,hGate,hMax⟩

#print axioms maximal_defect_at
#print axioms pair_failure_witness
end RevisitMaxDefect
