import GroupedLedger
import WideBatchLedger
import Transpose16
namespace SelectionProjection.Certificate.WideGeneral

/-- Rare charged groups use the existing general checker, but no longer
transmit deterministic cut geometry, duplicate state rows, class arrays
or class-coverage masks. All decoded data is checked normally. -/
structure MixedCompactGroup where
  d : ℕ
  u : ℕ
  charge : ℕ
  ref : ℕ
  reverse : Bool
  permWord : ℕ
  pairWord : ℕ
  pairCount : ℕ
  deriving Inhabited

def mixedCompactCut (q:WordClaim) (D U:ℕ):PackedCut :=
  let n:=q.n
  let retained:=(List.range n).filter fun i=>!(D.testBit i||U.testBit i)
  let m:=retained.length
  let kp:=(List.range n).map fun i=>retained.idxOf i
  let row:=fun i=>laneSlice q.word 16 i
  let col:=fun i=>laneSlice (transposeWord16 q.word) 16 i
  let category:=fun i=>
    if D.testBit i then
      if row i&&&U=row i then 1 else 0
    else if U.testBit i then
      if col i&&&D=col i then 3 else 4
    else 2
  let key:=fun i=>n*category i+i
  let z:=(List.range n).map fun i=>((List.range n).filter fun j=>key j<key i).length
  ⟨m,D,U,kp.toArray,retained.toArray,z.toArray⟩

def mixedCompactRawGroup (q:WordClaim) (g:MixedCompactGroup):GroupedGeneral.RawGroup :=
  let cut:=mixedCompactCut q g.d g.u
  let perm:=(List.range cut.m).map fun i=>laneSlice g.permWord 4 i
  let reps:=(List.range g.pairCount).map fun i=>
    let p:=laneSlice g.pairWord 8 i
    (p/16,p%16)
  ⟨⟨cut,g.charge,⟨g.ref,perm.toArray,g.reverse,none,0⟩⟩,reps⟩

def mixedCompactClasses (q:WordClaim):Array ℕ :=
  let rows:=wordRows q.n q.word
  let cols:=wordRows q.n (transposeWord16 q.word)
  ((List.range q.n).map fun i=>
    ((List.range q.n).find? fun j=>(rows[j]! == rows[i]!) && (cols[j]! == cols[i]!)).getD i).toArray

def mixedCompactCover (q:WordClaim) (classes:Array ℕ) (groups:List GroupedGeneral.RawGroup):ℕ :=
  (groups.flatMap GroupedGeneral.RawGroup.reps).foldl
    (fun w (i,j)=>w|||1<<<(q.n*classes[i]!+classes[j]!)|||1<<<(q.n*classes[j]!+classes[i]!)) 0

def decodeMixedCompactRule (q:WordClaim) (groups:List MixedCompactGroup):GroupedGeneral.GroupedRule :=
  let cls:=mixedCompactClasses q
  let raw:=groups.map (mixedCompactRawGroup q)
  .grouped raw cls (mixedCompactCover q cls raw)

end SelectionProjection.Certificate.WideGeneral
