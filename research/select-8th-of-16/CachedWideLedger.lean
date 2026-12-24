import CheckedWideStep
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

structure LaneRecord where
  P : ℕ
  Q : ℕ
  kept : ℕ
  target : ℕ
  extra : ℕ
  cover : ℕ
  deriving Inhabited

def LaneRecord.check (B : WideBatch) (l : ℕ) (r : LaneRecord) : Bool :=
  decide (r.P=laneSlice B.WP 256 l ∧ r.Q=laneSlice B.WQ 256 l ∧
    r.kept=laneSlice B.WS 256 l ∧ r.target=laneSlice B.WT 256 l ∧
    r.extra=laneSlice B.WE 256 l ∧ r.cover=laneSlice B.coverage 256 l)

structure CachedWideBatch where
  base : WideBatch
  lanes : Array LaneRecord

def CachedWideBatch.check (B : CachedWideBatch) : Bool :=
  B.base.check &&
  allNat B.lanes.size (fun i=>B.lanes[i]!.check B.base i)

theorem CachedWideBatch.check_sound {B : CachedWideBatch} (h:B.check=true) :
    B.base.check=true ∧ ∀ (i : ℕ) (r : LaneRecord),B.lanes[i]?=some r → r.check B.base i=true := by
  simp only [CachedWideBatch.check,Bool.and_eq_true,allNat_iff] at h
  refine ⟨h.1,?_⟩
  intro i r hr
  obtain ⟨hi,he⟩:=Array.getElem?_eq_some_iff.mp hr
  have hh:=h.2 ⟨i,hi⟩
  change B.lanes[i]!.check B.base i=true at hh
  rw [getElem!_pos B.lanes i hi,he] at hh
  exact hh

abbrev CacheLookup:=ℕ → Option CachedWideBatch
def CacheLookupSound (L : CacheLookup) : Prop := ∀ i B,L i=some B → B.check=true

def cachedLinkMask (BL : CacheLookup) (r : GroupLink) : ℕ :=
  match BL r.batch with
  | none=>0
  | some B=>match B.lanes[r.lane]? with
    | none=>0
    | some a=>a.cover

def cachedLinkCheck (L : WordLookup) (BL : CacheLookup)
    (n P k b : ℕ) (cuts : Array WordCut) (r : GroupLink) : Bool :=
  match cuts[r.cut]?,L r.ref,BL r.batch with
  | some G,some q,some B =>
    match B.lanes[r.lane]? with
    | none=>false
    | some a=>
      decide (0<n ∧ n≤16 ∧ 0<G.cut.m ∧ G.cut.m≤16 ∧
        r.lane<2^B.base.logSize ∧ q.n=G.cut.m ∧
        k-(maskSet n G.cut.d).card<G.cut.m ∧
        q.k=(if r.reverse then G.cut.m-1-(k-(maskSet n G.cut.d).card) else k-(maskSet n G.cut.d).card) ∧
        b-G.charge-1≤q.b ∧ a.P=P ∧ a.Q=q.oriented r.reverse ∧
        a.kept=G.kept ∧ a.target=2^G.cut.m-1 ∧ a.extra=G.extra)
  | _,_,_=>false

theorem cachedLinkCheck_sound {L : WordLookup} {BL : CacheLookup}
    {n P k b : ℕ} {cuts : Array WordCut} {r : GroupLink}
    (hp : WordLookupSound L) (hB : CacheLookupSound BL)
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
      obtain ⟨hb',hla⟩:=CachedWideBatch.check_sound (hB r.batch B hb)
      have hla':=hla r.lane a ha
      simp only [LaneRecord.check,decide_eq_true_eq] at hla'
      obtain ⟨hP,hQ,hS,hT,hE,hCover⟩:=hla'
      have hq' := hp r.ref q hq
      simp only [cachedLinkMask,hb,ha,hCover] at hbit
      exact wideBatchGroup_sound hb' hcut hn h16 hm hm16 hl hqn hq' hj hk hbudget
        (hP.symm.trans hpword) (hQ.symm.trans hqword) (hS.symm.trans hs)
        (hT.symm.trans ht) (hE.symm.trans he) hne hbit
  · contradiction

def cachedBatchBranchCheck {n : ℕ} (L : WordLookup) (BL : CacheLookup)
    (P k b : ℕ) (cuts : Array WordCut) (groups : List GroupLink)
    (reps : List (Fin n×Fin n)) (cls : Fin n → Fin n) (cover : ℕ) : Bool :=
  decide (0<b) &&
  cuts.toList.all (wordCutCheck n P k b) &&
  groups.all (cachedLinkCheck L BL n P k b cuts) &&
  wordUnionCoverageCheck (wordMatrix n P) k (groups.map (cachedLinkMask BL)) reps cls cover

theorem cachedBatchBranchCheck_sound {n : ℕ} {L : WordLookup} {BL : CacheLookup}
    {P k b : ℕ} {cuts : Array WordCut} {groups : List GroupLink}
    {reps : List (Fin n×Fin n)} {cls : Fin n → Fin n} {cover : ℕ}
    (hp:WordLookupSound L) (hb:CacheLookupSound BL)
    (h:cachedBatchBranchCheck L BL P k b cuts groups reps cls cover=true) :
    Hard (wordMatrix n P) k b := by
  simp only [cachedBatchBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hpos,hcuts⟩,hg⟩,hu⟩:=h
  have hc:∀ C∈cuts,wordCutCheck n P k b C=true:=by simpa using hcuts
  have he:b-1+1=b:=by omega
  have hf : ∀ w∈groups.map (cachedLinkMask BL), ∀ i j:Fin n,i≠j  → 
      w.testBit (16*i.val+j.val)=true  → 
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    exact cachedLinkCheck_sound hp hb hc (hg r hr) i j hne hbit
  simpa only [he] using wordUnionCoverageCheck_sound hf hu

def cachedLookupStep (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped cuts groups reps cls cover =>
      cachedBatchBranchCheck L BL c.word c.k c.b cuts groups
        (reps.map (fun (i,j)=>(pickFin hn i,pickFin hn j)))
        (fun i=>pickFin hn cls[i.val]!) cover
  else false

theorem cachedLookupStep_sound (L : WordLookup) (BL : CacheLookup) (c : WordClaim) (r : WordRule)
    (hp:WordLookupSound L) (hb:CacheLookupSound BL) (h:cachedLookupStep L BL c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [cachedLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r =>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped cuts groups reps cls cover =>
      exact cachedBatchBranchCheck_sound hp hb h
  · simp [cachedLookupStep,hn] at h

structure CheckedCacheBatch where
  data : CachedWideBatch
  sound : data.check=true

def localCacheLookup (prior : Array CheckedCacheBatch) : CacheLookup :=
  fun i=>prior[i]?.map CheckedCacheBatch.data

theorem localCacheLookup_sound (prior : Array CheckedCacheBatch) :
    CacheLookupSound (localCacheLookup prior) := by
  intro i q h
  unfold localCacheLookup at h
  cases he:prior[i]? with
  | none=>simp [he] at h
  | some c=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

def checkedCachedStep (prior : Array CheckedWordClaim) (batches : Array CheckedCacheBatch)
    (c : WordClaim) (r : WordRule)
    (h : cachedLookupStep (localWordLookup prior) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,cachedLookupStep_sound _ _ _ _ (localWordLookup_sound prior) (localCacheLookup_sound batches) h⟩

#print axioms checkedCachedStep
end SelectionProjection.Certificate.WideGeneral
