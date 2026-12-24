import CachedWideLedger
import CachedExtraGuard
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure GuardedCut where
  base : WordCut
  X : ℕ
  Y : ℕ

def guardedCutCheck (n P k b : ℕ) (G : GuardedCut) : Bool :=
  if hn:0<n then
    let C:=G.base.cut.unpack hn
    linearProjectionCheck (wordMatrix n P) C k b G.base.charge &&
    decide (G.base.kept=retainedWord n C.d C.u) &&
    allFin n (fun i=>
      (G.X.testBit i.val == C.xB (wordMatrix n P) i) &&
      (G.Y.testBit i.val == C.yB (wordMatrix n P) i)) &&
    allFin n (fun i=>allFin n (fun j=>
      !G.base.extra.testBit (16*i.val+j.val) || cachedExtraGuard C G.X G.Y i j))
  else false

theorem guardedCutCheck_sound {n P k b : ℕ} {G : GuardedCut}
    (h:guardedCutCheck n P k b G=true) : wordCutCheck n P k b G.base=true := by
  by_cases hn:0<n
  · simp only [guardedCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq,allFin_iff,beq_iff_eq] at h
    obtain ⟨⟨⟨hc,hs⟩,hxy⟩,he⟩:=h
    simp only [wordCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq,allFin_iff]
    refine ⟨⟨hc,hs⟩,?_⟩
    intro i j
    rw [←cachedExtraGuard_eq (hX:=fun i=>(hxy i).1) (hY:=fun i=>(hxy i).2)]
    exact he i j
  · simp [guardedCutCheck,hn] at h

def guardedBatchBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (cuts : Array GuardedCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n → Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (guardedCutCheck n P k b) &&
  groups.all (cachedLinkCheck L BL n P k b (cuts.map GuardedCut.base)) &&
  wordUnionCoverageCheck (wordMatrix n P) k (groups.map (cachedLinkMask BL)) reps cls cover

theorem guardedBatchBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {cuts : Array GuardedCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n → Fin n} {cover : ℕ}
    (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:guardedBatchBranchCheck L BL P k b cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  apply cachedBatchBranchCheck_sound (cuts:=cuts.map GuardedCut.base) hp hb
  simp only [guardedBatchBranchCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  simp only [cachedBatchBranchCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  obtain ⟨⟨⟨hp',hc⟩,hg⟩,hu⟩:=h
  refine ⟨⟨⟨hp',?_⟩,hg⟩,hu⟩
  intro C hC
  rw [Array.toList_map] at hC
  obtain ⟨G,hG,rfl⟩:=List.mem_map.mp hC
  exact guardedCutCheck_sound (hc G hG)

inductive GuardedRule where
  | other (r : Rule)
  | grouped (cuts : Array GuardedCut) (groups : List GroupLink) (reps : List (ℕ×ℕ))
      (classes : Array ℕ) (cover : ℕ)

def guardedLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : GuardedRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped cuts groups reps cls cover =>
      guardedBatchBranchCheck L BL c.word c.k c.b cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem guardedLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : GuardedRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:guardedLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [guardedLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped cuts groups reps cls cover =>
      exact guardedBatchBranchCheck_sound hp hb h
  · simp [guardedLookupStep,hn] at h

def checkedGuardedStep (prior : Array CheckedWordClaim) (batches : Array CheckedCacheBatch)
    (c : WordClaim) (r : GuardedRule)
    (h : guardedLookupStep (localWordLookup prior) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,guardedLookupStep_sound _ _ _ _ (localWordLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedGuardedStep
end SelectionProjection.Certificate.WideGeneral
