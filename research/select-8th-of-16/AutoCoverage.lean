import GlobalParentBatch
namespace SelectionProjection.Certificate.WideGeneral

/-- Derive *all* refuted oriented queries from a checked retained
relation. A query touching a deleted key is wasted at zero charge;
retained comparisons are covered exactly when the hard target
relation determines their orientation. Diagonals are excluded. -/
def planeMaxCoverage (W S F width:ℕ):ℕ :=
  let kept:=planeRect S S width
  let active:=planeRect F F width
  let outside:=active^^^(active&&&kept)
  ((W&&&kept)|||outside)&&&(active^^^(active&&&planeDiagMask width))

/-- Derive the true twin relation rather than transmitting an entire
redundant matrix of twin labels. The coverage checker will still
validate the resulting equivalence before using it. -/
def planeTwinBadAux (P width:ℕ):List (Fin 16)→ℕ
  | []=>0
  | z::zs=>planeDiffMask (planeColumn P width z.val) width|||
     planeDiffMask (planeRow P width z.val) width|||planeTwinBadAux P width zs

def planeDerivedTwins (P F width:ℕ):ℕ :=
  let active:=planeRect F F width
  active^^^(active&&&planeTwinBadAux P width (List.finRange 16))

def compactAutoC (PC QC S R width:ℕ) (rs:Route):ℕ :=
  strictNat (planeField PC width 120 5) fun n=>
  strictNat (planeField QC width 120 5) fun m=>
  strictNat (planeOrient (planeUpperDecode QC width) R width) fun q=>
  strictNat (planeVertexRoute (q|||planeDiag (planeRange16 m width) width) width rs) fun w=>
    planeMaxCoverage w S (planeRange16 n width) width

def compactAutoE (PC width:ℕ):ℕ :=
  strictNat (planeUpperDecode PC width) fun p=>
  strictNat (planeField PC width 120 5) fun n=>
    planeDerivedTwins p (planeRange16 n width) width

/-- No separate C or E matrix is supplied. The exact same soundness
theorem checks the derived masks, so a bug in derivation cannot prove
an incorrect claim. -/
def compactAutoBatchCheck (PC QC D U S R J Start width s:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat (compactAutoC pc qc S R width rs) fun c=>
  strictNat (compactAutoE pc width) fun e=>
    compactStrictFullBatchCheck pc qc D U S c R J e Start width s rs

theorem compactAutoBatchCheck_sound {PC QC D U S R J Start width s:ℕ} {rs:Route}
    (h:compactAutoBatchCheck PC QC D U S R J Start width s rs=true):
    compactStrictFullBatchCheck PC QC D U S (compactAutoC PC QC S R width rs) R J
      (compactAutoE PC width) Start width s rs=true := by
  simpa only [compactAutoBatchCheck,strictNat_eq] using h

/-- Retained keys are the active keys outside the two deleted sets.
Their target rank is the parent rank minus the lower-set size.
The existing exact cut/rank checks still certify these derived fields. -/
def compactAutoS (PC D U width:ℕ):ℕ :=
  strictNat (planeRange16 (planeField PC width 120 5) width) fun f=>
    f^^^(f&&&(D|||U))

def compactAutoJ (PC D width:ℕ):ℕ :=
  strictNat (planeField PC width 125 5) fun k=>
  strictNat (planePop D width 16) fun dc=>
    (planeAddAux k (planeFull width 5^^^dc) width (planeFullMask width) 5).1

def compactAutoCutBatchCheck (PC QC D U R Start width s:ℕ) (rs:Route):Bool :=
  strictNat PC fun pc=>
  strictNat QC fun qc=>
  strictNat (compactAutoS pc D U width) fun kept=>
  strictNat (compactAutoJ pc D width) fun j=>
    compactAutoBatchCheck pc qc D U kept R j Start width s rs

theorem compactAutoCutBatchCheck_sound {PC QC D U R Start width s:ℕ} {rs:Route}
    (h:compactAutoCutBatchCheck PC QC D U R Start width s rs=true):
    compactAutoBatchCheck PC QC D U (compactAutoS PC D U width) R
      (compactAutoJ PC D width) Start width s rs=true := by
  simpa only [compactAutoCutBatchCheck,strictNat_eq] using h

#print axioms compactAutoCutBatchCheck_sound
#print axioms compactAutoBatchCheck_sound
end SelectionProjection.Certificate.WideGeneral
