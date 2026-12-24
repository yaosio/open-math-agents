import WideBatchLedger
namespace SelectionProjection.Certificate.WideGeneral

structure CheckedWordClaim where
  data : WordClaim
  sound : data.Sound

structure CheckedWideBatch where
  data : WideBatch
  sound : data.check=true

def localWordLookup (prior : Array CheckedWordClaim) : WordLookup :=
  fun i=>prior[i]?.map CheckedWordClaim.data

theorem localWordLookup_sound (prior : Array CheckedWordClaim) :
    WordLookupSound (localWordLookup prior) := by
  intro i q h
  unfold localWordLookup at h
  cases he:prior[i]? with
  | none=>simp [he] at h
  | some c=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

def localBatchLookup (prior : Array CheckedWideBatch) : BatchLookup :=
  fun i=>prior[i]?.map CheckedWideBatch.data

theorem localBatchLookup_sound (prior : Array CheckedWideBatch) :
    BatchLookupSound (localBatchLookup prior) := by
  intro i q h
  unfold localBatchLookup at h
  cases he:prior[i]? with
  | none=>simp [he] at h
  | some c=>
    simp only [he,Option.map_some,Option.some.injEq] at h
    rw [←h]
    exact c.sound

/-- Local proof DAG: the checker sees only the exact claims and batches
used by this step. The data of each previously checked claim is retained
without unfolding its proof. -/
def checkedWideStep (prior : Array CheckedWordClaim) (batches : Array CheckedWideBatch)
    (c : WordClaim) (r : WordRule)
    (h : lookupStep (localWordLookup prior) (localBatchLookup batches) c r=true) : CheckedWordClaim :=
  ⟨c,lookupStep_sound _ _ _ _ (localWordLookup_sound prior) (localBatchLookup_sound batches) h⟩

#print axioms checkedWideStep
end SelectionProjection.Certificate.WideGeneral
