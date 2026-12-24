import GraphChunk
import WordRoot
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

inductive GraphRule where
  | word (r : WordRule)
  | adjacent (ref : ℕ)

def graphAdjacentCheck (L : WordLookup) (c : WordClaim) (ref : ℕ) : Bool :=
  match L ref with
  | none=>false
  | some q=>
    decide (0<c.k ∧ c.n=2*c.k+1 ∧ 2≤c.b ∧ c.word=0) &&
    sameClaim q ⟨2*c.k,c.k-1,c.b-2,0⟩

theorem graphAdjacentCheck_sound {L : WordLookup} {c : WordClaim} {ref : ℕ}
    (hp:WordLookupSound L) (h:graphAdjacentCheck L c ref=true) : c.Sound := by
  unfold graphAdjacentCheck at h
  cases he:L ref with
  | none=>simp [he] at h
  | some q=>
    simp only [he,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hk,hn,hb,hw⟩,hq⟩:=h
    have hq' := sameClaim_eq hq
    have H : (⟨2*c.k,c.k-1,c.b-2,0⟩ : WordClaim).Sound := hq' ▸ hp ref q he
    have hh := wordAdjacentMedian (n:=2*c.k) (k:=c.k) (b:=c.b-2)
      (by omega) hk (by omega) rfl H
    have hc : (⟨2*c.k+1,c.k,c.b-2+2,0⟩ : WordClaim)=c := by
      cases c
      simp_all
    exact hc ▸ hh

def graphRuleCheckGeneral (claims : Array WordClaim) (BL : CacheLookup)
    (external i : ℕ) (r : GraphRule) : Bool :=
  match claims[external+i]? with
  | none=>false
  | some c=>match r with
    | .word r=>cachedLookupStep (graphPrior claims (external+i)) BL c r
    | .adjacent ref=>graphAdjacentCheck (graphPrior claims (external+i)) c ref

def graphChunkCheckGeneral (claims : Array WordClaim) (BL : CacheLookup)
    (external : ℕ) (rules : Array GraphRule) : Bool :=
  decide (external+rules.size=claims.size) &&
  allNat rules.size (fun i=>match rules[i]? with
    | none=>false
    | some r=>graphRuleCheckGeneral claims BL external i r)

theorem graphChunkCheckGeneral_sound {claims : Array WordClaim} {BL : CacheLookup}
    {external : ℕ} {rules : Array GraphRule}
    (hB : CacheLookupSound BL) (hIn : GraphInputsSound claims external)
    (hc : graphChunkCheckGeneral claims BL external rules=true) :
    ∀ (i : ℕ) (q : WordClaim),claims[i]?=some q → q.Sound := by
  simp only [graphChunkCheckGeneral,Bool.and_eq_true,decide_eq_true_eq,allNat_iff] at hc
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
        simp only [hr,graphRuleCheckGeneral,heq,hq] at hh
        have hp:WordLookupSound (graphPrior claims j) := by
          intro i c hci
          unfold graphPrior at hci
          split at hci
          · rename_i hi'
            exact ih i hi' c hci
          · contradiction
        cases r with
        | word r=>exact cachedLookupStep_sound _ _ _ _ hp hB hh
        | adjacent ref=>exact graphAdjacentCheck_sound hp hh

#print axioms graphChunkCheckGeneral_sound
end SelectionProjection.Certificate.WideGeneral
