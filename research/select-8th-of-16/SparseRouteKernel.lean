import FastRectOps
namespace SelectionProjection.Certificate.WideGeneral

/-- A vector-packed vertex route. Every one of 17 separate arrays
of sixteen vertex planes undergoes the same per-lane vertex swap. -/
def sparseMask17 (S width:ℕ):ℕ :=
  repeatWord S (16*width) 4 ||| (S<<<(256*width))

def sparseVertexRoute (W width:ℕ):Route→ℕ
  | []=>W
  | (d,S)::rs=>strictNat (sparseVertexRoute W width rs) fun w=>
    strictNat (sparseMask17 S width) fun M=>swapMasked w M (d*width)

def sparseRectSum (V width:ℕ) (tr:BitRoute):List ℕ→ℕ
  | []=>0
  | j::js=>strictNat (planeRectFast (laneSlice V (16*width) (2*j))
       (laneSlice V (16*width) (2*j+1)) width tr) fun R=>
    strictNat (sparseRectSum V width tr js) fun S=>R|||S

def sparseRecover (packed width diag:ℕ) (rs:Route) (tr:BitRoute):ℕ :=
  strictNat (sparseVertexRoute packed width rs) fun V=>
  strictNat (sparseRectSum V width tr (List.range 8)) fun W=>
  strictNat (laneSlice V (16*width) 16) fun active=>
    W|||((planeRectFast active active width tr)&&&diag)

end SelectionProjection.Certificate.WideGeneral
