import FastPlaneRect
namespace SelectionProjection.Certificate.WideGeneral

def planeVertexStageFast (W S width d:ℕ) (tr:BitRoute):ℕ :=
  let F:=planeFull width 16
  let R:=planeRectFast S F width tr
  let C:=planeRectFast F S width tr
  swapMasked (swapMasked W C (d*width)) R (16*d*width)

theorem planeVertexStageFast_eq (W S width d:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeVertexStageFast W S width d tr=planeVertexStage W S width d := by
  simp only [planeVertexStageFast,planeVertexStage,planeRectFast_eq _ _ _ _ ht]

def planeVertexRouteFast (W width:ℕ) (tr:BitRoute):Route→ℕ
  | []=>W
  | (d,S)::rs=>planeVertexStageFast (planeVertexRouteFast W width tr rs) S width d tr

theorem planeVertexRouteFast_eq (W width:ℕ) (tr:BitRoute) (rs:Route)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeVertexRouteFast W width tr rs=planeVertexRoute W width rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>rcases r; simp [planeVertexRouteFast,planeVertexRoute,planeVertexStageFast_eq _ _ _ _ _ ht,ih]

def planeCutMasksFastCheck (P F D U S width:ℕ) (tr:BitRoute):Bool :=
  decide (D|||U|||S=F ∧ D&&&U=0 ∧ D&&&S=0 ∧ U&&&S=0 ∧
    P&&&planeRectFast (U|||S) D width tr=0 ∧ P&&&planeRectFast U (D|||S) width tr=0)

theorem planeCutMasksFastCheck_eq (P F D U S width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeCutMasksFastCheck P F D U S width tr=planeCutMasksCheck P F D U S width := by
  simp only [planeCutMasksFastCheck,planeCutMasksCheck,planeRectFast_eq _ _ _ _ ht]

def planeDiffMaskFast (A width:ℕ) (tr:BitRoute):ℕ :=
  let B:=planeFull width 16^^^A
  planeRectFast A B width tr|||planeRectFast B A width tr

theorem planeDiffMaskFast_eq (A width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeDiffMaskFast A width tr=planeDiffMask A width := by
  simp only [planeDiffMaskFast,planeDiffMask,planeRectFast_eq _ _ _ _ ht]

def planeTwinBadFastAux (P width:ℕ) (tr:BitRoute):List (Fin 16)→ℕ
  | []=>0
  | z::zs=>planeDiffMaskFast (planeColumn P width z.val) width tr|||
     planeDiffMaskFast (planeRow P width z.val) width tr|||planeTwinBadFastAux P width tr zs

theorem planeTwinBadFastAux_eq (P width:ℕ) (tr:BitRoute) (zs:List (Fin 16))
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeTwinBadFastAux P width tr zs=planeTwinBadAux P width zs := by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>simp [planeTwinBadFastAux,planeTwinBadAux,planeDiffMaskFast_eq _ _ _ ht,ih]

def planeDerivedTwinsFast (P F width:ℕ) (tr:BitRoute):ℕ :=
  strictNat (planeRectFast F F width tr) fun active=>
    active^^^(active&&&planeTwinBadFastAux P width tr (List.finRange 16))

theorem planeDerivedTwinsFast_eq (P F width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeDerivedTwinsFast P F width tr=planeDerivedTwins P F width := by
  simp only [planeDerivedTwinsFast,planeDerivedTwins,strictNat_eq,planeRectFast_eq _ _ _ _ ht,planeTwinBadFastAux_eq _ _ _ _ ht]

def planeBoolProductFastAux (A B width:ℕ) (tr:BitRoute):List (Fin 16)→ℕ
  | []=>0
  | z::zs=>planeRectFast (planeColumn A width z.val) (planeRow B width z.val) width tr|||
      planeBoolProductFastAux A B width tr zs

theorem planeBoolProductFastAux_eq (A B width:ℕ) (tr:BitRoute) (zs:List (Fin 16))
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeBoolProductFastAux A B width tr zs=planeBoolProductAux A B width zs := by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>simp [planeBoolProductFastAux,planeBoolProductAux,planeRectFast_eq _ _ _ _ ht,ih]

def planeBoolProductFast (A B width:ℕ) (tr:BitRoute):ℕ:=
  planeBoolProductFastAux A B width tr (List.finRange 16)

theorem planeBoolProductFast_eq (A B width:ℕ) (tr:BitRoute)
    (ht:tr=transposeRoute.map fun p=>(p.1*width,planeConst width 256 p.2)):
    planeBoolProductFast A B width tr=planeBoolProduct A B width := by
  simp only [planeBoolProductFast,planeBoolProduct,planeBoolProductFastAux_eq _ _ _ _ _ ht]

#print axioms planeBoolProductFast_eq
end SelectionProjection.Certificate.WideGeneral
