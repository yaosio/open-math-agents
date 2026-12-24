import IndexedCache
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

local instance : Inhabited PackedTopo := ⟨⟨#[],#[],#[]⟩⟩
local instance : Inhabited WordClaim := ⟨⟨0,0,0,0⟩⟩

structure IndexCutEntry where
  parent : ℕ
  base : RankedGeoCut

def indexCutData (topos : Array PackedTopo) (entries : Array IndexCutEntry) : Array WordCut :=
  entries.map fun G=>sharedCut topos[G.parent]! G.base.base.toWordCut

def indexCutCheck (n P k b : ℕ) (topos : Array PackedTopo) (entries : Array IndexCutEntry)
    (parent id : ℕ) : Bool :=
  match entries[id]? with
  | none=>false
  | some G=>decide (G.parent=parent) &&
    rankedGeoCutCheck n P k b topos[parent]! G.base

theorem indexCutCheck_sound {n P k b parent id : ℕ}
    {topos : Array PackedTopo} {entries : Array IndexCutEntry}
    {G : WordCut} (hn:0<n) (h16:n≤16)
    (hZ:packedTopoCheck n P topos[parent]! = true)
    (h:indexCutCheck n P k b topos entries parent id=true)
    (hg:(indexCutData topos entries)[id]?=some G) :
    BlockCutSound hn P k b G := by
  unfold indexCutCheck at h
  simp only [indexCutData,Array.getElem?_map] at hg
  cases he:entries[id]? with
  | none=>simp [he] at h
  | some a=>
    simp only [he,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [he,Option.map_some,Option.some.injEq] at hg
    obtain ⟨hpar,hc⟩:=h
    rw [hpar] at hg
    rw [←hg]
    simp only [rankedGeoCutCheck,Bool.and_eq_true] at hc
    exact sharedWordCutCheck_sound hn h16 hZ (geoSharedWordCutCheck_sound hn hc.1)

def indexedGeoBranchCheck (p : WordClaim) (hn:0<p.n) (L : WordLookup)
    (claims : Array WordClaim) (topos : Array PackedTopo) (entries : Array IndexCutEntry)
    (bs : Array (IndexedBatch claims (indexCutData topos entries)))
    (parent pivot : ℕ) (cutIds : List ℕ)
    (groups : List IndexedLink) (cls : Fin p.n→Fin p.n) (mode : CoverageMode) : Bool :=
    decide (0<p.b) &&
    indexedSameClaim claims[parent]! p &&
    cutIds.all (indexCutCheck p.n p.word p.k p.b topos entries parent) &&
    groups.all (indexedLinkCheck L bs p parent cutIds) &&
    modeCheck hn p.word p.k topos[parent]! pivot (groups.map (indexedLinkMask bs)) cls mode

-- Use dependent rank n=p.n directly, avoiding any transport in the emitter.
theorem indexedGeoBranchCheck_sound {L : WordLookup}
    {claims : Array WordClaim} {topos : Array PackedTopo} {entries : Array IndexCutEntry}
    {bs : Array (IndexedBatch claims (indexCutData topos entries))}
    {p : WordClaim} {parent pivot : ℕ} {cutIds : List ℕ}
    {groups : List IndexedLink} {cls : Fin p.n→Fin p.n} {mode : CoverageMode}
    (hn:0<p.n) (h16:p.n≤16) (hp:WordLookupSound L)
    (h:indexedGeoBranchCheck p hn L claims topos entries bs parent pivot cutIds groups cls mode=true) :
    p.Sound := by
  simp only [indexedGeoBranchCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hpos,hpar⟩,hc⟩,hg⟩,hu⟩:=h
  have hZ:=modeCheck_topo hn hu
  have he:p.b-1+1=p.b:=by omega
  have hf : ∀ w∈groups.map (indexedLinkMask bs), ∀ i j:Fin p.n,i≠j →
      w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree p.n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix p.n p.word)) p.k (p.b-1+1) := by
    intro w hw i j hne hbit
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hw
    rw [he]
    apply indexedLinkCheck_sound hp (indexedSameClaim_eq hpar) _ (hg r hr) i j hne hbit
    intro id hid G hG hn'
    exact indexCutCheck_sound hn' h16 hZ (hc id hid) hG
  simpa only [WordClaim.Sound,he] using modeCheck_sound hn h16 hf hu

inductive IndexedGeoRule where
  | other (r : Rule)
  | grouped (parent pivot : ℕ) (cutIds : List ℕ)
      (groups : List IndexedLink) (classes : Array ℕ) (mode : CoverageMode)

def indexedGeoLookupStep (L : WordLookup)
    (claims : Array WordClaim) (topos : Array PackedTopo) (entries : Array IndexCutEntry)
    (bs : Array (IndexedBatch claims (indexCutData topos entries)))
    (c : WordClaim) (r : IndexedGeoRule) : Bool :=
  if hn:0<c.n then
    decide (c.n≤16) &&
    match r with
    | .other r=>GroupedGeneral.lookupStep (checkedWordLookup L) (toPacked c) (.other r)
    | .grouped parent pivot cutIds groups cls mode=>
      indexedGeoBranchCheck c hn L claims topos entries bs parent pivot cutIds groups
        (fun i=>pickFin hn cls[i.val]!) mode
  else false

theorem indexedGeoLookupStep_sound (L : WordLookup)
    (claims : Array WordClaim) (topos : Array PackedTopo) (entries : Array IndexCutEntry)
    (bs : Array (IndexedBatch claims (indexCutData topos entries))) (c : WordClaim) (r : IndexedGeoRule)
    (hp:WordLookupSound L) (h:indexedGeoLookupStep L claims topos entries bs c r=true) : c.Sound := by
  by_cases hn:0<c.n
  · simp only [indexedGeoLookupStep,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨h16,h⟩:=h
    cases r with
    | other r=>
      rw [←toPacked_sound h16]
      exact GroupedGeneral.lookupStep_sound _ _ _ (checkedWordLookup_sound hp) h
    | grouped parent pivot cuts groups cls mode=>
      exact indexedGeoBranchCheck_sound hn h16 hp h
  · simp [indexedGeoLookupStep,hn] at h

def checkedIndexedGeoStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (claims : Array WordClaim) (topos : Array PackedTopo) (entries : Array IndexCutEntry)
    (bs : Array (IndexedBatch claims (indexCutData topos entries))) (c : WordClaim) (r : IndexedGeoRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : indexedGeoLookupStep (dataLookup data) claims topos entries bs c r=true) :
    CheckedWordClaim :=
  ⟨c,indexedGeoLookupStep_sound _ _ _ _ _ _ _ (hd ▸ listDataLookup_sound prior) h⟩

#print axioms checkedIndexedGeoStepPure
end SelectionProjection.Certificate.WideGeneral
