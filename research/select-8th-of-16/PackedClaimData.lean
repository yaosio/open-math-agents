import LookupTree
namespace SelectionProjection.Certificate.MaskGeneral

/-- The claim table can be stored as integer words rather than
nested array literals. The verifier reasons about the decoded claim
returned by lookup, not about any external encoding assertion. -/
def decodePackedClaim (w : ℕ) : PackedClaim :=
  let n := w &&& 31
  let k := (w >>> 5) &&& 31
  let b := (w >>> 10) &&& 63
  ⟨n,k,b,Array.ofFn (fun i : Fin n => (w >>> (16+16*i.val)) &&& 65535)⟩

def packedClaimLookup (width : ℕ) (t : LookupTree (List ℕ)) : ClaimLookup :=
  fun i => (treeBlockLookup width t i).map decodePackedClaim
end SelectionProjection.Certificate.MaskGeneral
