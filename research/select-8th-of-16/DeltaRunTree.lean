import AutoCoverage
import RunStarts
namespace SelectionProjection.Certificate.WideGeneral

/-- Sorted claim IDs are represented by delta + five-bit log run size.
The decoder is ordinary structural recursion; exact validity, length,
lookup and coverage are still checked on the resulting RunTable. -/
def deltaRunLeaves (prev:ℕ):List ℕ→List RunTable
  | []=>[]
  | w::ws=>
    let i:=prev+w/32
    .run i (w%32)::deltaRunLeaves i ws

def mergeRunPass : List RunTable→List RunTable
  | a::b::xs=>.join a b::mergeRunPass xs
  | xs=>xs

def mergeRunTree : ℕ→List RunTable→RunTable
  | 0,[]=>.run 0 0
  | 0,a::_=>a
  | _+1,[]=>.run 0 0
  | _+1,[a]=>a
  | fuel+1,a::b::xs=>mergeRunTree fuel (mergeRunPass (a::b::xs))

def deltaRunTree (fuel:ℕ) (codes:List ℕ):RunTable :=
  mergeRunTree fuel (deltaRunLeaves 0 codes)

end SelectionProjection.Certificate.WideGeneral
