import PlaneRect
namespace SelectionProjection.Certificate.WideGeneral

def planeFull (width n:ℕ):ℕ := (1<<<(width*n))-1

def planeDiagMask (width:ℕ):ℕ :=
  packLaneList width ((List.range 256).map fun i=>if i/16=i%16 then (1<<<width)-1 else 0)

def planeDiag (A width:ℕ):ℕ := planeRect A A width&&&planeDiagMask width

def planeVertexStage (W S width d:ℕ):ℕ :=
  let F:=planeFull width 16
  let R:=planeRect S F width
  let C:=planeRect F S width
  swapMasked (swapMasked W C (d*width)) R (16*d*width)

def planeVertexRoute (W width:ℕ):Route→ℕ
  | []=>W
  | (d,S)::rs=>planeVertexStage (planeVertexRoute W width rs) S width d

def planeVertexValid (width:ℕ) (r:ℕ×ℕ):Bool :=
  decide (0<r.1 ∧ r.1<16 ∧ r.2&&&(r.2<<<(r.1*width))=0 ∧
    r.2<<<(r.1*width)<1<<<(16*width))

def planeRefCheck (P S W width:ℕ):Bool :=
  let needed:=(P&&&planeRect S S width)|||planeDiag S width
  decide (needed&&&W=needed)

def planeCoverCheck (W S E C width:ℕ):Bool :=
  decide (C&&&((W&&&planeRect S S width)|||E)=C)
end SelectionProjection.Certificate.WideGeneral
