import PlaneZeroGroup
import PlaneBlockOr
namespace SelectionProjection.Certificate.WideGeneral
open Finset MaskGeneral

def ClaimTable.Sound (T:PackedClaimTable):Prop :=
  ∀ i,i<T.count→(T.claim i).Sound

def ClaimTable.Step (T:PackedClaimTable) (i:ℕ):Prop :=
  (∀ j,j<i→(T.claim j).Sound) → (T.claim i).Sound

/-- This proof is instantiated once, independently of the size of the
certificate. No chain of a separate kernel proof term for every node
is needed. -/
theorem claimTable_sound {T:PackedClaimTable}
    (h:∀ i,i<T.count→ClaimTable.Step T i):ClaimTable.Sound T := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    apply h i hi
    intro j hj
    exact ih j hj (hj.trans hi)

/-- A checked whole-table OR finds the actual comparison-group lane
that rules out the given representative. The group must name the
same parent and an earlier member of the immutable claim table. -/
theorem planeParentGroup {T:PackedClaimTable} {id W required width l s:ℕ}
    (hl:l+2^s≤width)
    (hOR:planeBlockOrCheck W required s=true)
    (hEarlier:∀ j,j<id→(T.claim j).Sound)
    (hGroup:∀ a,a<2^s→∀ i j:Fin (T.claim id).n,i≠j→
      (planeWord W width (l+a) 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<id ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim id).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim id).n (T.claim id).word))
          (T.claim id).k (T.claim id).b))
    (hn:(T.claim id).n≤16)
    {i j:Fin (T.claim id).n} (hne:i≠j)
    (hr:(planeWord required width l 256).testBit (16*i.val+j.val)=true):
    ∀ x y:Tree (T.claim id).n,¬selectsWithin (.cmp i j x y)
      (rel (wordMatrix (T.claim id).n (T.claim id).word)) (T.claim id).k (T.claim id).b := by
  let p:Fin 256:=⟨16*i.val+j.val,by have:=i.isLt;have:=j.isLt;omega⟩
  obtain ⟨a,ha,hb⟩:=planeBlockOrCheck_sound hOR hl p hr
  obtain ⟨r,hr,hproof⟩:=hGroup a ha i j hne hb
  exact hproof (hEarlier r hr)

/-- Representative-class coverage only refers to one packed mask per
parent. Every covered comparison is justified by a group selected
from an entire verified lane block, not a manually built proof term. -/
theorem planeParentStep {T:PackedClaimTable} {id W required width l s:ℕ}
    {reps:List (Fin (T.claim id).n×Fin (T.claim id).n)}
    {cls:Fin (T.claim id).n→Fin (T.claim id).n} {cover:ℕ}
    (hl:l+2^s≤width)
    (hOR:planeBlockOrCheck W required s=true)
    (hGroup:∀ a,a<2^s→∀ i j:Fin (T.claim id).n,i≠j→
      (planeWord W width (l+a) 256).testBit (16*i.val+j.val)=true→
      ∃ ref,ref<id ∧ ((T.claim ref).Sound→∀ x y:Tree (T.claim id).n,
        ¬selectsWithin (.cmp i j x y) (rel (wordMatrix (T.claim id).n (T.claim id).word))
          (T.claim id).k (T.claim id).b))
    (hn:(T.claim id).n≤16) (hb:0<(T.claim id).b)
    (hCover:wordUnionCoverageCheck (wordMatrix (T.claim id).n (T.claim id).word)
      (T.claim id).k [planeWord required width l 256] reps cls cover=true):
    ClaimTable.Step T id := by
  intro hearlier
  have hE:(T.claim id).b-1+1=(T.claim id).b:=by omega
  have hF:∀ w∈[planeWord required width l 256],
      ∀ i j:Fin (T.claim id).n,i≠j→w.testBit (16*i.val+j.val)=true→
      ∀ a t:Tree (T.claim id).n,¬selectsWithin (.cmp i j a t)
      (rel (wordMatrix (T.claim id).n (T.claim id).word))
      (T.claim id).k ((T.claim id).b-1+1):=by
    intro w hw
    simp only [List.mem_singleton] at hw
    subst w
    rw [hE]
    exact fun i j hne hr=>planeParentGroup hl hOR hearlier hGroup hn hne hr
  unfold WordClaim.Sound
  simpa only [hE] using wordUnionCoverageCheck_sound hF hCover

#print axioms claimTable_sound
#print axioms planeParentStep
end SelectionProjection.Certificate.WideGeneral
