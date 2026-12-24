import PackedExtraData
namespace SelectionProjection.Certificate.MaskGeneral
open CoverageGeneral

def unpackCachedExtraRule (xs : List ℕ) : ExtraRule :=
  if xs[0]! == 8 then
    let a:=xs[1]!
    ⟨.reference (ClassGeneral.unpackRef a),#[ClassGeneral.fields xs[2]! xs[3]! 16],#[]⟩
  else unpackExtraRule xs

def packedCachedExtraLookup (width : ℕ) (t : LookupTree (List (List ℕ))) :
    ℕ → Option ExtraRule :=
  fun i => (treeBlockLookup width t i).map unpackCachedExtraRule
end SelectionProjection.Certificate.MaskGeneral
