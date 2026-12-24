import StrictPlaneCheck
namespace SelectionProjection.Certificate.WideGeneral

/-- The enormous run-tree syntax is unnecessary: 24 bits of ID and
8 bits of run-length exponent per leaf. A structurally recursive
balanced decoder reconstructs the ordinary checked RunTable. Its
validity and exact size are still checked, so malformed data cannot
be used as a proof. -/
def packedRunLeaf (W i:ℕ):RunTable :=
  let v:=laneSlice W 32 i
  .run (v%2^24) (v/2^24)

def packedRunTree (W:ℕ):ℕ→ℕ→ℕ→RunTable
  | 0,i,_=>packedRunLeaf W i
  | fuel+1,i,count=>
    if count≤1 then packedRunLeaf W i
    else
      let h:=count/2
      .join (packedRunTree W fuel i h) (packedRunTree W fuel (i+h) (count-h))

end SelectionProjection.Certificate.WideGeneral
