import NeededBatch
import MakeCache
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset
def neededCacheCheck (B : CachedWideBatch) : Bool :=
  neededCheck B.base &&
  allNat B.lanes.size (fun i=>B.lanes[i]!.check B.base i)
def NeededCacheLookupSound (L : CacheLookup) : Prop :=
  ∀ i B,L i=some B → neededCacheCheck B=true
theorem neededCacheCheck_sound {B : CachedWideBatch} (h:neededCacheCheck B=true) :
    neededCheck B.base=true ∧ ∀ (i : ℕ) (r : LaneRecord),B.lanes[i]?=some r  →  r.check B.base i=true := by
  simp only [neededCacheCheck,Bool.and_eq_true,allNat_iff] at h
  refine ⟨h.1,?_⟩
  intro i r hr
  obtain ⟨hi,he⟩:=Array.getElem?_eq_some_iff.mp hr
  have hh:=h.2 ⟨i,hi⟩
  change B.lanes[i]!.check B.base i=true at hh
  rw [getElem!_pos B.lanes i hi,he] at hh
  exact hh

theorem neededLinkCheck_sound {L : WordLookup} {BL : CacheLookup}
    {n P k b : ℕ} {cuts : Array WordCut} {r : GroupLink}
    (hp : WordLookupSound L) (hB : NeededCacheLookupSound BL)
    (hC : ∀ G∈cuts,wordCutCheck n P k b G=true)
    (hc : cachedLinkCheck L BL n P k b cuts r=true)
    (i j : Fin n) (hne:i≠j)
    (hbit:(cachedLinkMask BL r).testBit (16*i.val+j.val)=true) :
    ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k b := by
  unfold cachedLinkCheck at hc
  split at hc
  · rename_i G q B hg hq hb
    cases ha:B.lanes[r.lane]? with
    | none=>simp [ha] at hc
    | some a=>
      simp only [ha,decide_eq_true_eq] at hc
      obtain ⟨hn,h16,hm,hm16,hl,hqn,hj,hk,hbudget,hpword,hqword,hs,ht,he⟩:=hc
      have hcut:=hC G (Array.mem_iff_getElem?.mpr ⟨r.cut,hg⟩)
      obtain ⟨hb',hla⟩:=neededCacheCheck_sound (hB r.batch B hb)
      have hla':=hla r.lane a ha
      simp only [LaneRecord.check,decide_eq_true_eq] at hla'
      obtain ⟨hP,hQ,hS,hT,hE,hCover⟩:=hla'
      have hq' := hp r.ref q hq
      simp only [cachedLinkMask,hb,ha,hCover] at hbit
      exact neededBatchGroup_sound hb' hcut hn h16 hm hm16 hl hqn hq' hj hk hbudget
        (hP.symm.trans hpword) (hQ.symm.trans hqword) (hS.symm.trans hs)
        (hT.symm.trans ht) (hE.symm.trans he) hne hbit
  · contradiction

theorem neededBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {cuts : Array WordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n  →  Fin n} {cover : ℕ}
    (hp:WordLookupSound L) (hb:NeededCacheLookupSound BL)
    (h:cachedBatchBranchCheck L BL P k b cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  simp only [cachedBatchBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  have hc:∀ C∈cuts,wordCutCheck n P k b C=true:=by simpa using hcuts
  have he:b-1+1=b:=by omega
  have hf : ∀ w∈groups.map (cachedLinkMask BL), ∀ i j:Fin n,i≠j   →  
      w.testBit (16*i.val+j.val)=true   →  
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact neededLinkCheck_sound hp hb hc (hg r hr) i j hne hbit
  simpa only [he] using wordUnionCoverageCheck_sound hf hu

def neededLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped cuts groups reps cls cover =>
      cachedBatchBranchCheck L BL c.word c.k c.b cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem neededLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule)
    (hp:WordLookupSound L) (hb:NeededCacheLookupSound BL) (h:neededLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [neededLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped cuts groups reps cls cover =>
      exact neededBranchCheck_sound hp hb h
  · simp [neededLookupStep,hn] at h

structure CheckedNeededBatch where
  data : CachedWideBatch
  sound : neededCacheCheck data=true

def localNeededLookup (prior : Array CheckedNeededBatch) : CacheLookup :=
  fun i=>prior[i]?.map CheckedNeededBatch.data

theorem localNeededLookup_sound (prior : Array CheckedNeededBatch) :
    NeededCacheLookupSound (localNeededLookup prior) := by
  intro i q h
  unfold localNeededLookup at h
  cases he:prior[i]? with
  | none=>simp [he] at h
  | some c=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

def checkedNeededStep (prior : Array CheckedWordClaim) (batches : Array CheckedNeededBatch)
    (c : WordClaim) (r : WordRule)
    (h : neededLookupStep (localWordLookup prior) (localNeededLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,neededLookupStep_sound _ _ _ _ (localWordLookup_sound prior) (localNeededLookup_sound batches) h⟩

#print axioms checkedNeededStep
end SelectionProjection.Certificate.WideGeneral
