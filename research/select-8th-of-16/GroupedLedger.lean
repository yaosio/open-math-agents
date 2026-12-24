import GroupedCoverage
import NatLookupLedger
namespace SelectionProjection.Certificate.GroupedGeneral
open MaskGeneral

structure RawGroup where
  spec : GroupSpec
  reps : List (ℕ×ℕ)

inductive GroupedRule where
  | other (r : Rule)
  | grouped (groups : List RawGroup) (classes : Array ℕ) (cover : ℕ)
  deriving Inhabited

def groupUnpack {n : ℕ} (hn : 0<n) (g : RawGroup) : CoveredGroup n :=
  ⟨g.spec,g.reps.map fun (i,j)=>(pickFin hn i,pickFin hn j)⟩

def lookupStep (lookup : ClaimLookup) (c : PackedClaim) (r : GroupedRule) : Bool :=
  match r with
  | .other (.reference R) => fusedProjectedRefCheckL lookup c.n c.rows c.k c.b R
  | .other r => NatGeneral.lookupStep lookup c r
  | .grouped groups classes cover =>
    if hn : 0<c.n then
      if c.b=0 then false else
      groupedCoverageCheck lookup c.rows c.k (c.b-1) (groups.map (groupUnpack hn))
        (fun i=>pickFin hn classes[i.val]!) cover
    else false

theorem lookupStep_sound (lookup : ClaimLookup) (c : PackedClaim) (r : GroupedRule)
    (hp : LookupSound lookup) (h : lookupStep lookup c r=true) : c.Sound := by
  cases r with
  | other r =>
    cases r <;> simp only [lookupStep] at h
    all_goals try exact NatGeneral.lookupStep_sound lookup c _ hp h
    exact fusedProjectedRefCheckL_sound hp h
  | grouped groups classes cover =>
    by_cases hn:0<c.n
    · simp only [lookupStep,dif_pos hn] at h
      split at h
      · contradiction
      · have hh:=groupedCoverageCheck_sound hp h
        have he:c.b-1+1=c.b := by omega
        unfold PackedClaim.Sound
        simpa only [he] using hh
    · simp [lookupStep,hn] at h

def checkAt (C : ClaimLookup) (R : ℕ → Option GroupedRule) (i : ℕ) : Bool :=
  match C i,R i with
  | some c,some r => lookupStep (fun j=>if j<i then C j else none) c r
  | _,_=>false

theorem checkAt_sound (C : ClaimLookup) (R : ℕ → Option GroupedRule) (N : ℕ)
    (h : ∀ i<N,checkAt C R i=true) : ∀ i<N,∀ c,C i=some c → c.Sound := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi c hc
    have hh:=h i hi
    unfold checkAt at hh
    rw [hc] at hh
    cases hr:R i with
    | none => simp [hr] at hh
    | some r =>
      simp only [hr] at hh
      apply lookupStep_sound _ c r _ hh
      intro j d hd
      by_cases hj:j<i
      · exact ih j hj (hj.trans hi) d (by simpa [hj] using hd)
      · simp [hj] at hd

theorem checkRange_sound (C : ClaimLookup) (R : ℕ → Option GroupedRule) (N : ℕ)
    (h : (List.range' 0 N).all (checkAt C R)=true) :
    ∀ i<N,∀ c,C i=some c → c.Sound := by
  apply checkAt_sound C R N
  intro i hi
  exact List.all_eq_true.mp h i (by simp [List.mem_range',hi])
#print axioms checkRange_sound
end SelectionProjection.Certificate.GroupedGeneral
