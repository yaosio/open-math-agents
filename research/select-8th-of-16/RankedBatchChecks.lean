import RankedGeoLedger
namespace SelectionProjection.Certificate.WideGeneral
structure LocalRankedCheck where
  data : List WordClaim
  batches : Array CheckedDiagonalBatch
  claim : WordClaim
  rule : RankedDirectGeoRule

def LocalRankedCheck.check (x : LocalRankedCheck) : Bool :=
  rankedDirectGeoLookupStep (dataLookup x.data) (localDiagonalLookup x.batches) x.claim x.rule

theorem localRankedCheckAt (xs : Array LocalRankedCheck)
    (h : xs.toList.all LocalRankedCheck.check=true) (i : Fin xs.size) :
    xs[i.val].check=true := by
  apply List.all_eq_true.mp h
  have hm : xs[i.val] ∈ xs := by
    exact Array.mem_iff_getElem?.mpr ⟨i.val,Array.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩⟩
  simpa using hm

def localRankedStep (x : LocalRankedCheck) (prior : List CheckedWordClaim)
    (hd : prior.map CheckedWordClaim.data=x.data) (h : x.check=true) : CheckedWordClaim :=
  checkedRankedGeoStepPure prior x.data x.batches x.claim x.rule hd h

#print axioms localRankedCheckAt
#print axioms localRankedStep
end SelectionProjection.Certificate.WideGeneral
