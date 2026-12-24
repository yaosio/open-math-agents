import PackLaneList
namespace SelectionProjection.Certificate.WideGeneral

def dataLookup (prior : List WordClaim) : WordLookup := fun i=>prior[i]?

theorem listDataLookup_sound (prior : List CheckedWordClaim) :
    WordLookupSound (dataLookup (prior.map CheckedWordClaim.data)) := by
  intro i q h
  unfold dataLookup at h
  rw [List.getElem?_map] at h
  cases he:prior[i]? with
  | none => simp [he] at h
  | some c =>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

def checkedCachedStepPure (prior : List CheckedWordClaim) (data : List WordClaim)
    (batches : Array CheckedCacheBatch) (c : WordClaim) (r : WordRule)
    (hd : prior.map CheckedWordClaim.data=data)
    (h : cachedLookupStep (dataLookup data) (localCacheLookup batches) c r=true) :
    CheckedWordClaim :=
  ⟨c,cachedLookupStep_sound _ _ _ _ (hd ▸ listDataLookup_sound prior) (localCacheLookup_sound batches) h⟩

theorem inputListSound (prior : List CheckedWordClaim) (data : List WordClaim)
    (h : prior.map CheckedWordClaim.data=data) :
    ∀ i : Fin data.length, data[i.val].Sound := by
  intro i
  have hi : i.val<prior.length := by
    have he:=congrArg List.length h
    simp at he
    exact he.symm ▸ i.isLt
  have hm : (prior.map CheckedWordClaim.data)[i.val]? = some data[i.val] := by
    rw [h]
    simp [i.isLt]
  rw [List.getElem?_map,List.getElem?_eq_getElem hi] at hm
  have hs := Option.some.inj hm
  change prior[i.val].data=data[i.val] at hs
  rw [←hs]
  exact prior[i.val].sound

#print axioms inputListSound
#print axioms checkedCachedStepPure
end SelectionProjection.Certificate.WideGeneral
