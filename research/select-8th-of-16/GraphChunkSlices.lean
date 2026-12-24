import GraphChunkLocal
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

def graphSliceCheck (claims : Array WordClaim) (BL : CacheLookup)
    (lo : ℕ) (rules : Array LocalGraphRule) : Bool :=
  allNat rules.size (fun i=>match rules[i]? with
    | none=>false
    | some r=>graphLocalRuleCheck claims BL (lo+i) 0 r)

theorem graphSliceCheck_covers {claims : Array WordClaim} {BL : CacheLookup}
    {lo : ℕ} {rules : Array LocalGraphRule}
    (h:graphSliceCheck claims BL lo rules=true)
    (j : ℕ) (hj:j<rules.size) :
    ∃ r,graphLocalRuleCheck claims BL (lo+j) 0 r=true := by
  simp only [graphSliceCheck,allNat_iff] at h
  have hh:=h ⟨j,hj⟩
  cases he:rules[j]? with
  | none=>simp [he] at hh
  | some r=>
    simp only [he] at hh
    exact ⟨r,hh⟩

theorem graphCovered_sound {claims : Array WordClaim} {BL : CacheLookup}
    {external : ℕ}
    (hB : CacheLookupSound BL) (hIn : GraphInputsSound claims external)
    (hSteps : ∀ j, external≤j → j<claims.size →
      ∃ r,graphLocalRuleCheck claims BL j 0 r=true) :
    ∀ (i : ℕ) (q : WordClaim),claims[i]?=some q → q.Sound := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro q hq
    by_cases he:j<external
    · exact hIn j q he hq
    · obtain ⟨hj,_⟩:=Array.getElem?_eq_some_iff.mp hq
      obtain ⟨r,hh⟩:=hSteps j (by omega) hj
      apply graphLocalRuleCheck_sound hq _ hB hh
      intro i c hci
      unfold graphPrior at hci
      split at hci
      · rename_i hi'
        exact ih i hi' c hci
      · contradiction

theorem graphCoveredLocal_sound {claims : Array WordClaim} {external : ℕ}
    (hIn : GraphInputsSound claims external)
    (hSteps : ∀ j, external≤j → j<claims.size →
      ∃ bs : Array CheckedCacheBatch, ∃ r,graphLocalRuleCheck claims (localCacheLookup bs) j 0 r=true) :
    ∀ (i : ℕ) (q : WordClaim),claims[i]?=some q → q.Sound := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro q hq
    by_cases he:j<external
    · exact hIn j q he hq
    · obtain ⟨hj,_⟩:=Array.getElem?_eq_some_iff.mp hq
      obtain ⟨bs,r,hh⟩:=hSteps j (by omega) hj
      apply graphLocalRuleCheck_sound hq _ (localCacheLookup_sound bs) hh
      intro i c hci
      unfold graphPrior at hci
      split at hci
      · rename_i hi'
        exact ih i hi' c hci
      · contradiction

#print axioms graphCoveredLocal_sound
#print axioms graphCovered_sound
#print axioms graphSliceCheck_covers
end SelectionProjection.Certificate.WideGeneral
