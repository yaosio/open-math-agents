import RevisitMaxDefect
namespace RevisitFreshBarrier
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 9000000

/-- At a maximum-stock one-defect state, any row other than
the cleared target has stock less than twice its lock: a
neutral positive step would keep at least that target clear. -/
theorem no_neutral_capacity {n M W p q r g:ℕ} (hn:0<n) (h:Reach n M W)
    (hq:q.Prime) (hr:r.Prime) (hne:r≠q)
    (hQ:v q W=0) (hg:0<g) (hgL:g∣v r M+1)
    (hGate:∀j:ℕ,G r (v r M+1)∣W*G r j↔g∣j)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p q Z→Z≤W):
    v r W<2*g:=by
  have hW:0<W:=(invariant hn h).2.1
  obtain ⟨δ,hd,hD,hBound,hQuiet⟩:=RevisitClearedGate.cleared_pair_short hr hq hne
    (by omega:0<v r M+1) hW hg hgL hGate hQ
  have hDef:v r W<δ:=by
    by_contra! hs
    obtain ⟨V,hR,hGrow,hCap,hOther⟩:=row_jump hn h hr hd hgL hGate hD hs
    have hQ':v q (G r (v r M+δ+1))=v q (G r (v r M+1)):=by
      simpa [add_assoc,add_comm δ 1] using hQuiet
    have hh:=hOther q hne.symm
    rw [hQ,hQ',zero_add] at hh
    have hZero:v q V=0:=by omega
    have hBound:=hMax _ V hR (Or.inr hZero)
    omega
  exact hDef.trans_le hBound

/-- Any fresh residual prime in a maximal one-defect state is
squarefree in stock and its successor is divisible by the
cleared target. The unfinished target cannot itself be fresh. -/
theorem fresh_barrier {n M W p q r:ℕ} (hn:0<n) (h:Reach n M W)
    (hq:q.Prime) (hr:r.Prime) (hQ:v q W=0)
    (hFresh:¬r∣M) (hStock:r∣W)
    (hMax:∀m Z:ℕ,Reach n m Z→OneClear p q Z→Z≤W):
    r≠p∧r≠q∧v r W=1∧q∣r+1:=by
  have hW:0<W:=(invariant hn h).2.1
  have hV:0<v r W:=hr.factorization_pos_of_dvd hW.ne' hStock
  have hrq:r≠q:=by intro he;subst r;omega
  have hE:v r M=0:=Nat.factorization_eq_zero_of_not_dvd hFresh
  have hGate:∀j:ℕ,G r (v r M+1)∣W*G r j↔1∣j:=by
    intro j
    rw [hE,zero_add]
    simp [G]
  have hL:(1:ℕ)∣v r M+1:=one_dvd _
  have hBound:=no_neutral_capacity hn h hq hr hrq hQ (by decide:0<(1:ℕ)) hL hGate hMax
  have hV1:v r W=1:=by omega
  obtain ⟨V,hR,hGrow,hCap,hOther⟩:=row_jump hn h hr (by decide:0<(1:ℕ)) hL hGate (dvd_refl _) (by omega:1≤v r W)
  have hVr:v r V=0:=by omega
  have hrp:r≠p:=by
    intro he
    subst r
    have hh:=hMax _ V hR (Or.inl hVr)
    omega
  refine ⟨hrp,hrq,hV1,?_⟩
  by_contra! hNo
  have hNew:v q (G r (v r M+1+1))=0:=by
    rw [hE]
    have he:G r (0+1+1)=r+1:=by simp [G,Finset.sum_range_succ,add_comm]
    rw [he]
    exact Nat.factorization_eq_zero_of_not_dvd hNo
  have hOld:v q (G r (v r M+1))=0:=by
    rw [hE]
    simp [G,v]
  have hBalance:=hOther q hrq.symm
  rw [hQ,hNew,hOld,add_zero,add_zero] at hBalance
  have hMax':=hMax _ V hR (Or.inr hBalance)
  omega

#print axioms no_neutral_capacity
#print axioms fresh_barrier
end RevisitFreshBarrier
