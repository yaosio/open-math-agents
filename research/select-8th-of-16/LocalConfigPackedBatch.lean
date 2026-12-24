import PackedLeafLedger
namespace SelectionProjection.Certificate.WideGeneral

structure NodeConfig where
  data : WordClaim
  prior : List WordClaim
  batches : Array CheckedCacheBatch
  rule : WordRule

def NodeConfig.check (N : NodeConfig) : Bool :=
  packedLeafLookupStep (dataLookup N.prior) (localCacheLookup N.batches) N.data N.rule

def configBatchCheck (nodes : List NodeConfig) : Bool :=
  nodes.all NodeConfig.check

theorem configBatch_at {nodes : List NodeConfig} (h:configBatchCheck nodes=true)
    {i : ℕ} {N : NodeConfig} (hi:nodes[i]?=some N) : N.check=true := by
  exact List.all_eq_true.mp h N (List.mem_iff_getElem?.mpr ⟨i,hi⟩)

def checkedConfig (N : NodeConfig) (prior : List CheckedWordClaim)
    (hd:prior.map CheckedWordClaim.data=N.prior)
    (h:N.check=true) : CheckedWordClaim :=
  checkedPackedLeafStepPure prior N.prior N.batches N.data N.rule hd h

#print axioms checkedConfig
#print axioms configBatch_at
end SelectionProjection.Certificate.WideGeneral
