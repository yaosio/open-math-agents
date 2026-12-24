import PureChunkLedger
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def graphPrior (claims : Array WordClaim) (j : ℕ) : WordLookup :=
  fun i=>if i<j then claims[i]? else none

def graphRuleCheck (claims : Array WordClaim) (BL : CacheLookup)
    (external i : ℕ) (r : WordRule) : Bool :=
  match claims[external+i]? with
  | none=>false
  | some c=>cachedLookupStep (graphPrior claims (external+i)) BL c r

def graphChunkCheck (claims : Array WordClaim) (BL : CacheLookup)
    (external : ℕ) (rules : Array WordRule) : Bool :=
  decide (external+rules.size=claims.size) &&
  allNat rules.size (fun i=>match rules[i]? with
    | none=>false
    | some r=>graphRuleCheck claims BL external i r)

def GraphInputsSound (claims : Array WordClaim) (external : ℕ) : Prop :=
  ∀ (i : ℕ) (q : WordClaim), i<external → claims[i]?=some q → q.Sound

theorem graphChunkCheck_sound {claims : Array WordClaim} {BL : CacheLookup}
    {external : ℕ} {rules : Array WordRule}
    (hB : CacheLookupSound BL) (hIn : GraphInputsSound claims external)
    (hc : graphChunkCheck claims BL external rules=true) :
    ∀ (i : ℕ) (q : WordClaim),claims[i]?=some q → q.Sound := by
  simp only [graphChunkCheck,Bool.and_eq_true,decide_eq_true_eq,allNat_iff] at hc
  obtain ⟨hlen,hc⟩:=hc
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro q hq
    by_cases he:j<external
    · exact hIn j q he hq
    · obtain ⟨hj,_⟩:=Array.getElem?_eq_some_iff.mp hq
      have hi:j-external<rules.size:=by omega
      have heq:external+(j-external)=j:=by omega
      have hh:=hc ⟨j-external,hi⟩
      cases hr:rules[j-external]? with
      | none=>simp [hr] at hh
      | some r=>
        simp only [hr,graphRuleCheck,heq,hq] at hh
        apply cachedLookupStep_sound _ _ _ _ _ hB hh
        intro i c hci
        unfold graphPrior at hci
        split at hci
        · rename_i hi'
          exact ih i hi' c hci
        · contradiction

theorem graphInputsOfList (external : List WordClaim) (rest : Array WordClaim)
    (H : ∀ i : Fin external.length,external[i.val].Sound) :
    GraphInputsSound (external.toArray++rest) external.length := by
  intro i q hi hq
  have hi':i<external.toArray.size:=by simpa using hi
  rw [Array.getElem?_append_left hi'] at hq
  have hh:external[i]?=some q:=by simpa using hq
  rw [List.getElem?_eq_getElem hi,Option.some.injEq] at hh
  rw [←hh]
  exact H ⟨i,hi⟩

#print axioms graphInputsOfList
#print axioms graphChunkCheck_sound
end SelectionProjection.Certificate.WideGeneral
