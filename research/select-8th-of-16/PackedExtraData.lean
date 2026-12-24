import CoverageLookupLedger
import LookupTree
import PackedDecode
namespace SelectionProjection.Certificate.MaskGeneral
open CoverageGeneral
abbrev pf := ClassGeneral.field
abbrev pfs := ClassGeneral.fields

/-- Compact integer-only rule data, including the projected row cache and
once-per-cut extra reference. No trusted claim about the encoding is used:
the semantic ledger validates every decoded rule. -/
def unpackExtraRule (xs : List ℕ) : ExtraRule :=
  let a:=xs[1]!
  let b:=xs[2]!
  let c:=xs[3]!
  match xs[0]! with
  | 0 => ⟨.wordKey (pfs a 16 16) (pf b 0 16) (pf b 16 4),#[],#[]⟩
  | 1 =>
    let l:=pf c 0 17
    let u:=pf c 17 17
    ⟨.phi (pfs a 16 16) (pfs b l 16).toList (pfs xs[4]! u 16).toList,#[],#[]⟩
  | 2 => ⟨.reference (ClassGeneral.unpackRef a),#[],#[]⟩
  | 3 =>
    let count:=pf a 0 8
    let reps:=pf a 8 8
    let cls:=pf a 16 64
    let cuts:=((xs.drop 4).take count).map ClassGeneral.unpackCutSpec
    let choices:=(((xs.drop (4+3*count)).take reps).map ClassGeneral.unpackChoice).toArray
    let projected:=((List.range count).map fun i =>
      pfs xs[4+count+i]! cuts[i]!.cut.m 16).toArray
    let extras:=((List.range count).map fun i =>
      let z:=xs[4+2*count+i]!
      if z.testBit 0 then some (ClassGeneral.unpackRef (z>>>1)) else none).toArray
    ⟨.classFirst cuts.toArray
      ((pfs b reps 8).map fun z => (pf z 0 4,pf z 4 4))
      (pfs cls 16 4) #[c] choices,projected,extras⟩
  | 4 => ⟨.rankTwo,#[],#[]⟩
  | 5 => ⟨.zero,#[],#[]⟩
  | 6 => ⟨.opening (ClassGeneral.unpackRef a)
      ((xs.drop 2).map fun z => ⟨pf z 0 4,pf z 4 4,pfs (z>>>8) 16 4⟩),#[],#[]⟩
  | _ => ⟨.key (pf a 0 16) (pf a 16 4),#[],#[]⟩

def packedExtraLookup (width : ℕ) (t : LookupTree (List (List ℕ))) :
    ℕ → Option ExtraRule :=
  fun i => (treeBlockLookup width t i).map unpackExtraRule
end SelectionProjection.Certificate.MaskGeneral
