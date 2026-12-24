import GlobalSharedRectBatch
import FastRunGather
namespace SelectionProjection.Certificate.WideGeneral
set_option maxHeartbeats 200000000

/-- Bind a block of the immutable claim table once, and retrieve every
run in it without repeatedly walking the global tree. Incorrect block
labels fall back to the original exact accessor. -/
def RunTable.packFromBlock {h:ℕ} (t:BlockTree h) (i v:ℕ):RunTable→ℕ
  | .run j log=>strictNat (if j/256=i then laneSlice v 144 (j%256)+2^144*j
      else t.fastRecord j) fun w=>repeatWordStrict w 256 log
  | .join a b=>strictNat (a.packFromBlock t i v) fun x=>
      strictNat (b.packFromBlock t i v) fun y=>x|||y<<<(256*a.size)

theorem RunTable.packFromBlock_eq {h:ℕ} (t:BlockTree h) (i:ℕ) (r:RunTable):
    r.packFromBlock t i (t.get i)=r.packWith t.fastRecord 256 := by
  induction r with
  | run j log=>
    simp only [packFromBlock,strictNat_eq,repeatWordStrict_eq,packWith]
    unfold BlockTree.fastRecord
    split
    · rename_i hh
      rw [hh]
    · rfl
  | join a b ha hb=>simp only [packFromBlock,strictNat_eq,ha,hb,packWith]

inductive BlockRunTree where
  | block (i:ℕ) (r:RunTable)
  | join (a b:BlockRunTree)

def BlockRunTree.runs:BlockRunTree→RunTable
  | .block _ r=>r
  | .join a b=>.join a.runs b.runs

def BlockRunTree.packFast {h:ℕ} (t:BlockTree h):BlockRunTree→ℕ
  | .block i r=>strictNat (t.get i) fun v=>r.packFromBlock t i v
  | .join a b=>strictNat (a.packFast t) fun x=>
      strictNat (b.packFast t) fun y=>x|||y<<<(256*a.runs.size)

theorem BlockRunTree.packFast_eq {h:ℕ} (t:BlockTree h) (g:BlockRunTree):
    g.packFast t=g.runs.packWith t.fastRecord 256 := by
  induction g with
  | block i r=>simp only [packFast,strictNat_eq,RunTable.packFromBlock_eq,runs]
  | join a b ha hb=>simp only [packFast,strictNat_eq,ha,hb,runs,RunTable.packWith]

def GlobalAutoBatch.pcBlock {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree):ℕ :=
  strictNat (g.packFast t) fun v=>coordRouteWord v (B.logWidth+8) B.coords

def GlobalAutoBatch.qcBlock {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree):ℕ :=
  strictNat (g.packFast t) fun v=>
  strictNat (coordRouteWord v (B.logWidth+8) B.coords) fun w=>
    planeRoute w B.width 8 B.qRoute

theorem GlobalAutoBatch.pcBlock_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree) (hg:g.runs=B.pRuns):B.pcBlock t g=B.pc t := by
  simp only [pcBlock,BlockRunTree.packFast_eq,hg,pc]
theorem GlobalAutoBatch.qcBlock_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (g:BlockRunTree) (hg:g.runs=B.qRuns):B.qcBlock t g=B.qc t := by
  simp only [qcBlock,BlockRunTree.packFast_eq,hg,qc]

def GlobalAutoBatch.checkBlock {h:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (count:ℕ) (pg qg:BlockRunTree):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoSharedRectCheck (B.pcBlock t pg) (B.qcBlock t qg) B.d B.u B.reverse
    B.pRuns.starts B.width 7 M.diag M.asc B.vertexRoute M.tr

theorem GlobalAutoBatch.checkBlock_sound {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (pg qg:BlockRunTree) (hp:pg.runs=B.pRuns) (hq:qg.runs=B.qRuns)
    (hc:B.checkBlock M t count pg qg=true):B.checkSharedRect M t count=true := by
  simpa only [checkBlock,checkSharedRect,pcBlock_eq B t pg hp,qcBlock_eq B t qg hq] using hc

def GlobalAutoBatch.proofBlock {h count:ℕ} (B:GlobalAutoBatch) (M:CachedBatchMasks B.width)
    (t:BlockTree h) (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (pg qg:BlockRunTree) (hp:pg.runs=B.pRuns) (hq:qg.runs=B.qRuns)
    (hc:B.checkBlock M t count pg qg=true):GlobalBatchProof (t.table count) :=
  B.proofSharedRect M t hCapacity hCount (B.checkBlock_sound M t pg qg hp hq hc)

#print axioms GlobalAutoBatch.proofBlock
end SelectionProjection.Certificate.WideGeneral
