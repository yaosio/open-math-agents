import RevisitComponentNormalization
import RevisitRowInterval
import RevisitSharpPeriod
namespace RevisitOneDefectOptimum
open Finset Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

theorem forward_path {p e Z E W:ℕ} (hp:p.Prime)
    (h:RevisitMinimalDecomposition.Path p e Z E W)
    {n R:ℕ} (hR:0<R) (hC:p.Coprime R):
    Reach n (p^e*R) Z→Reach n (p^E*R) W:=by
  induction h with
  | nil e Z=>exact id
  | @cons e Z d V E W hd hDiv hGate hPay hEq hTail ih=>
    intro hReach
    have hForm:p^(e+d)*R=(p^e*R)*p^d:=by rw [pow_add];ring
    have hNext:Reach n (p^(e+d)*R) V:=
      Reach.up hReach ⟨p,e,d,R,hp,hd,hR,hC,rfl,hForm,hDiv,hPay,hEq⟩
    exact ih hNext

/-- Any affordable neutral shift reaches another protected state
and reduces the actual p-residual valuation by its full increment. -/
theorem protected_forward {n m Z p d g:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (hd:0<d) (hD:g∣v p m+1)
    (hGate:∀j:ℕ,G p (v p m+1)∣Z*G p j↔g∣j)
    (hgD:g∣d) (hStock:d≤v p Z)
    (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p)
    (hQuiet:∀r∈S,v r (G p (v p m+d+1))=v r (G p (v p m+1))):
    ∃M W:ℕ,Reach n M W∧v p W+d=v p Z∧∀r∈S,v r W=v r Z:=by
  obtain ⟨hm,hZ,_,_,_⟩:=invariant hn h
  obtain ⟨R,hR,hC,hmForm⟩:=RevisitDecision.factor_split hm hp
  let e:=v p m
  have hPay:p^d∣Z:=(hp.pow_dvd_iff_le_factorization hZ.ne').mpr hStock
  have hLegal:p^d*G p (e+1)∣Z*G p (e+1+d):=
    (RevisitLockedGate.move_iff hp (by omega) hD hGate).mpr ⟨hPay,hgD⟩
  obtain ⟨W,hW⟩:=hLegal
  have hEq:Z*G p (e+d+1)=W*p^d*G p (e+1):=by rw [show e+d+1=e+1+d by omega,hW];ring
  have hW0:0<W:=hZ.trans (RevisitPaidTransition.stock_increase hp.two_le hd hZ hEq)
  have hPath:=RevisitMinimalDecomposition.decompose hp d hZ hPay hEq
  have hReach:Reach n (p^(e+d)*R) W:=forward_path hp hPath hR hC (hmForm ▸ h)
  have hCap:=RevisitRowInterval.capacity_invariant hp (by omega:0<e+1) hZ hW0
    (show Z*G p (e+1+d)=W*p^d*G p (e+1) by rwa [show e+1+d=e+d+1 by omega])
  refine ⟨p^(e+d)*R,W,hReach,hCap.symm,?_⟩
  intro r hr
  have hBal:=RevisitNeutralPeriod.valuation_balance (r:=r) hp hZ hW0 hEq
  have hNe:r≠p:=(hS r hr).2
  have hQ:v r (G p (e+d+1))=v r (G p (e+1)):=hQuiet r hr
  rw [if_neg hNe,hQ,add_zero] at hBal
  omega

/-- Among all reachable states with the prescribed other target
primes clear, a state of minimum p-residual has no affordable
positive lock-compatible neutral shift. This is an exact
quantifier reduction, not a proof that the minimum is zero. -/
theorem min_defect_obstruction {n m Z p:ℕ} (hn:0<n) (h:Reach n m Z)
    (hp:p.Prime) (S:Finset ℕ) (hS:∀r∈S,r.Prime∧r≠p)
    (hClear:∀r∈S,v r Z=0):
    ∃M W g:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W≤v p Z∧
      0<g∧g∣v p M+1∧(∀j:ℕ,G p (v p M+1)∣W*G p j↔g∣j)∧
      (∀ δ : ℕ, 0<δ → g ∣ δ → (∀r∈S,v r (G p (v p M+δ+1))=v r (G p (v p M+1)))→
        v p W<δ):=by
  classical
  let P (s:ℕ):Prop:=∃M W:ℕ,Reach n M W∧(∀r∈S,v r W=0)∧v p W=s
  have hP:∃s,P s:=⟨v p Z,m,Z,h,hClear,rfl⟩
  let s:=Nat.find hP
  obtain ⟨M,W,hR,hC,hV⟩:=Nat.find_spec hP
  have hs:s≤v p Z:=Nat.find_min' hP ⟨m,Z,h,hClear,rfl⟩
  obtain ⟨g,hg,hgL,hGate⟩:=RevisitLockedGate.exists_locked_gate (Z:=W) hp (by omega:0<v p M+1)
  refine ⟨M,W,g,hR,hC,by omega,hg,hgL,hGate,?_⟩
  intro δ hd hgD hQ
  by_contra! hStock
  obtain ⟨M',W',hR',hV',hOthers⟩:=protected_forward hn hR hp hd hgL hGate hgD hStock S hS hQ
  have hC':∀r∈S,v r W'=0:=fun r hr=>(hOthers r hr).trans (hC r hr)
  have hs':s≤v p W':=Nat.find_min' hP ⟨M',W',hR',hC',rfl⟩
  omega

#print axioms protected_forward
#print axioms min_defect_obstruction
end RevisitOneDefectOptimum
