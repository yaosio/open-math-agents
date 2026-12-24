import GraphChunkGeneral
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

structure LocalGraphRule where
  refs : List (ℕ×WordClaim)
  rule : GraphRule

def localGraphRefs (refs : List (ℕ×WordClaim)) : WordLookup :=
  fun i=>(refs[i]?).map Prod.snd

def localGraphRefsCheck (claims : Array WordClaim) (j : ℕ)
    (refs : List (ℕ×WordClaim)) : Bool :=
  refs.all fun (i,q)=>
    decide (i<j) &&
    match claims[i]? with
    | some c=>sameClaim c q
    | none=>false

theorem localGraphRefs_sound {claims : Array WordClaim} {j : ℕ}
    {refs : List (ℕ×WordClaim)}
    (hp:WordLookupSound (graphPrior claims j))
    (h:localGraphRefsCheck claims j refs=true) :
    WordLookupSound (localGraphRefs refs) := by
  intro i q hq
  unfold localGraphRefs at hq
  cases he:refs[i]? with
  | none=>simp [he] at hq
  | some r=>
    simp only [he,Option.map_some,Option.some.injEq] at hq
    have hm:r∈refs:=List.mem_iff_getElem?.mpr ⟨i,he⟩
    have hh:=List.all_eq_true.mp h r hm
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    obtain ⟨hj,hc⟩:=hh
    cases h' : claims[r.1]? with
    | none=>simp [h'] at hc
    | some c=>
      simp only [h'] at hc
      have hsame:=sameClaim_eq hc
      have hlookup:graphPrior claims j r.1=some c := by simp [graphPrior,hj,h']
      exact hq ▸ hsame ▸ hp r.1 c hlookup

def graphLocalRuleCheck (claims : Array WordClaim) (BL : CacheLookup)
    (external i : ℕ) (r : LocalGraphRule) : Bool :=
  match claims[external+i]? with
  | none=>false
  | some c=>
    localGraphRefsCheck claims (external+i) r.refs &&
    match r.rule with
    | .word r0=>cachedLookupStep (localGraphRefs r.refs) BL c r0
    | .adjacent ref=>graphAdjacentCheck (localGraphRefs r.refs) c ref

theorem graphLocalRuleCheck_sound {claims : Array WordClaim} {BL : CacheLookup}
    {j : ℕ} {q : WordClaim} {r : LocalGraphRule}
    (hq:claims[j]?=some q)
    (hp:WordLookupSound (graphPrior claims j)) (hB:CacheLookupSound BL)
    (h:graphLocalRuleCheck claims BL j 0 r=true) : q.Sound := by
  simp only [graphLocalRuleCheck,Nat.add_zero,hq,Bool.and_eq_true] at h
  obtain ⟨hrefs,h⟩:=h
  have hl:=localGraphRefs_sound hp hrefs
  cases hr:r.rule with
  | word u=>
    rw [hr] at h
    exact cachedLookupStep_sound _ _ _ _ hl hB h
  | adjacent ref=>
    rw [hr] at h
    exact graphAdjacentCheck_sound hl h

def graphChunkLocalCheck (claims : Array WordClaim) (BL : CacheLookup)
    (external : ℕ) (rules : Array LocalGraphRule) : Bool :=
  decide (external+rules.size=claims.size) &&
  allNat rules.size (fun i=>match rules[i]? with
    | none=>false
    | some r=>graphLocalRuleCheck claims BL (external+i) 0 r)

theorem graphChunkLocalCheck_sound {claims : Array WordClaim} {BL : CacheLookup}
    {external : ℕ} {rules : Array LocalGraphRule}
    (hB : CacheLookupSound BL) (hIn : GraphInputsSound claims external)
    (hc : graphChunkLocalCheck claims BL external rules=true) :
    ∀ (i : ℕ) (q : WordClaim),claims[i]?=some q → q.Sound := by
  simp only [graphChunkLocalCheck,Bool.and_eq_true,decide_eq_true_eq,allNat_iff] at hc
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
        simp only [hr,heq] at hh
        apply graphLocalRuleCheck_sound hq _ hB hh
        intro i c hci
        unfold graphPrior at hci
        split at hci
        · rename_i hi'
          exact ih i hi' c hci
        · contradiction

#print axioms graphChunkLocalCheck_sound
end SelectionProjection.Certificate.WideGeneral
