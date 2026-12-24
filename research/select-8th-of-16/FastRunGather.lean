import DirectAutoCoverage
namespace SelectionProjection.Certificate.WideGeneral

/-- Force each prefix ID before constructing the next delta-coded run. -/
def fastDeltaLeaves (prev:ℕ):List ℕ→List RunTable
  | []=>[]
  | w::ws=>strictNat (prev+w/32) fun i=>.run i (w%32)::fastDeltaLeaves i ws

theorem fastDeltaLeaves_eq (prev:ℕ) (codes:List ℕ):
    fastDeltaLeaves prev codes=deltaRunLeaves prev codes := by
  induction codes generalizing prev with
  | nil=>rfl
  | cons w ws ih=>simp [fastDeltaLeaves,deltaRunLeaves,strictNat_eq,ih]

def fastDeltaTree (fuel:ℕ) (codes:List ℕ):RunTable :=
  mergeRunTree fuel (fastDeltaLeaves 0 codes)

theorem fastDeltaTree_eq (fuel:ℕ) (codes:List ℕ):
    fastDeltaTree fuel codes=deltaRunTree fuel codes := by
  simp [fastDeltaTree,deltaRunTree,fastDeltaLeaves_eq]

/-- A single evaluation of each repeated word and subtree size. -/
def repeatWordStrict (w width:ℕ):ℕ→ℕ
  | 0=>w
  | k+1=>strictNat (repeatWordStrict w width k) fun a=>a|||(a<<<(width*2^k))

theorem repeatWordStrict_eq (w width k:ℕ):repeatWordStrict w width k=repeatWord w width k := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [repeatWordStrict,repeatWord,strictNat_eq,ih]

def RunTable.packStrict (f:ℕ→ℕ) (w:ℕ):RunTable→ℕ
  | .run i log=>strictNat (f i) fun v=>repeatWordStrict v w log
  | .join a b=>strictNat (a.packStrict f w) fun x=>
    strictNat (b.packStrict f w) fun y=>
    x|||(y<<<(w*a.size))

theorem RunTable.packStrict_eq (f:ℕ→ℕ) (w:ℕ) (R:RunTable):
    R.packStrict f w=R.packWith f w := by
  induction R with
  | run i log=>simp [packStrict,packWith,strictNat_eq,repeatWordStrict_eq]
  | join a b ha hb=>simp [packStrict,packWith,strictNat_eq,ha,hb]

def GlobalAutoBatch.pcStrict {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):ℕ :=
  strictNat (B.pRuns.packStrict t.fastRecord 256) fun v=>
    coordRouteWord v (B.logWidth+8) B.coords

def GlobalAutoBatch.qcStrict {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):ℕ :=
  strictNat (B.qRuns.packStrict t.fastRecord 256) fun v=>
  strictNat (coordRouteWord v (B.logWidth+8) B.coords) fun w=>
    planeRoute w B.width 8 B.qRoute

theorem GlobalAutoBatch.pcStrict_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):
    B.pcStrict t=B.pc t := by simp [pcStrict,pc,RunTable.packStrict_eq]

theorem GlobalAutoBatch.qcStrict_eq {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h):
    B.qcStrict t=B.qc t := by simp [qcStrict,qc,RunTable.packStrict_eq]

def GlobalAutoBatch.checkStrict {h:ℕ} (B:GlobalAutoBatch) (t:BlockTree h) (count:ℕ):Bool :=
  B.pRuns.idsValid count && B.qRuns.idsValid count &&
  decide (B.pRuns.size=B.width) && decide (B.qRuns.size=B.width) &&
  coordTransposeCheck B.logWidth 8 B.coords &&
  B.qRoute.all (planeStageValid B.width) &&
  compactAutoDirectCheck (B.pcStrict t) (B.qcStrict t) B.d B.u B.reverse
    B.pRuns.starts B.width 7 B.vertexRoute

theorem GlobalAutoBatch.checkStrict_sound {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hc:B.checkStrict t count=true):B.checkDirect t count=true := by
  simpa [checkStrict,checkDirect,pcStrict_eq,qcStrict_eq] using hc

def GlobalAutoBatch.proofStrict {h count:ℕ} (B:GlobalAutoBatch) (t:BlockTree h)
    (hCapacity:count≤2^h*256) (hCount:count≤2^32)
    (hc:B.checkStrict t count=true):GlobalBatchProof (t.table count) :=
  B.proofDirect t hCapacity hCount (B.checkStrict_sound t hc)

#print axioms GlobalAutoBatch.proofStrict
end SelectionProjection.Certificate.WideGeneral
