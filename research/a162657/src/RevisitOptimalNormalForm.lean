import RevisitComponentNormalization
import RevisitDefectRankBound
namespace RevisitOptimalNormalForm
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 12000000

/-- Fix the one unfinished prime p. Among reachable states
keeping all other specified target primes clear, minimize its
stock valuation, then the witness size. At the same optimum:
1. every off-target helper is rigid,
2. the remaining p-stock pays no positive neutral increment,
3. the rank-only neutral bound holds.
This normal form preserves the possible zero optimum; it does
not assert that the zero optimum always exists. -/
theorem optimal {n m Z p:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (hpN:p∣n) (S:Finset ℕ)
    (hS:∀r∈S,r.Prime∧r≠p∧r∣n) (hClear:∀r∈S,v r Z=0):
    ∃M W g B:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧
      v p W≤v p Z∧0<g∧g∣B∧B∣v p M+1∧
      v p W<B*((S.card+1)*(S.card+1).factorial+1)∧
      (∀ q L R : ℕ, q.Prime → 0<L → 0<R → q.Coprime R →
        M=q^(L-1)*R → n.Coprime q →
        ∀ j : ℕ, G q L∣W*G q j ↔ L∣j)∧
      (∀ δ : ℕ, 0<δ → g∣δ →
        (∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)))→v p W<δ):=by
  classical
  let P (s:ℕ):Prop:=∃M W:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W=s
  have hP:∃s,P s:=⟨v p Z,m,Z,h,hClear,rfl⟩
  let s:=Nat.find hP
  obtain ⟨M0,W0,hR0,hC0,hV0⟩:=Nat.find_spec hP
  let Q (M:ℕ):Prop:=∃W:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W=s
  have hQ:∃M,Q M:=⟨M0,W0,hR0,hC0,hV0⟩
  let M:=Nat.find hQ
  obtain ⟨W,hR,hC,hV⟩:=Nat.find_spec hQ
  have hLe:s≤v p Z:=Nat.find_min' hP ⟨m,Z,h,hClear,rfl⟩
  have hSP:∀r∈S,r.Prime∧r≠p:=fun r hr=>⟨(hS r hr).1,(hS r hr).2.1⟩
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=W) hp (by omega:0<v p M+1)
  have hNoShift:∀δ:ℕ,0<δ→g∣δ→(∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)))→v p W<δ:=by
    intro δ hd hgD hQuiet
    by_contra! hStock
    obtain ⟨M',W',hR',hV',hOthers⟩:=
      RevisitOneDefectOptimum.protected_forward hn hR hp hd hgL hGate hgD hStock S hSP hQuiet
    have hC':∀r∈S,v r W'=0:=fun r hr=>(hOthers r hr).trans (hC r hr)
    have hs':s≤v p W':=Nat.find_min' hP ⟨M',W',hR',hC',rfl⟩
    omega
  obtain ⟨B,δ,hB,hGB,hBL,hd,hBδ,hBound,hQuiet⟩:=
    RevisitRankNeutral.rank_neutral hp (by omega:0<v p M+1) hg hgL S hSP
  have hQuiet':∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)):=by
    intro r hr
    simpa [add_assoc,add_comm δ 1] using hQuiet r hr
  have hs:=hNoShift δ hd (hGB.trans hBδ) hQuiet'
  refine ⟨M,W,g,B,hR,hC,by omega,hg,hGB,hBL,lt_of_lt_of_le hs hBound,?_,hNoShift⟩
  intro q L R hq hL hR0 hCop hM hnq
  have hne:p≠q:=by
    intro he
    subst q
    exact ((hp.coprime_iff_not_dvd).mp hnq.symm) hpN
  obtain ⟨g',hg',hg'L,hGate'⟩:=RevisitLockedGate.exists_locked_gate (Z:=W) hq hL
  have he:g'=L:=by
    by_contra! hne'
    have hLt:g'<L:=lt_of_le_of_ne (Nat.le_of_dvd hL hg'L) hne'
    obtain ⟨M',W',hR',hLt',hGcd',hVal⟩:=
      RevisitComponentNormalization.reverse_minimum_helper hn hR hq hL hR0 hCop hM hnq hg' hg'L hLt hGate'
    have hC':∀r∈S,v r W'=0:=by
      intro r hr
      have hrne:r≠q:=by
        intro he
        subst r
        exact ((hq.coprime_iff_not_dvd).mp hnq.symm) (hS q hr).2.2
      have hh:=hVal r hrne
      rw [hC r hr] at hh
      omega
    have hVal':v p W'≤v p W:=hVal p hne
    have hMin':s≤v p W':=Nat.find_min' hP ⟨M',W',hR',hC',rfl⟩
    have hEq':v p W'=s:=by omega
    have hSmall:Q M':=⟨W',hR',hC',hEq'⟩
    have hMle:M≤M':=Nat.find_min' hQ hSmall
    omega
  simpa [he] using hGate'

#print axioms optimal
end RevisitOptimalNormalForm
