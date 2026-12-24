import PackedClassRules
namespace SelectionProjection.Certificate.ClassGeneral

/-- All data decoding is untrusted: the decoded objects must still
pass the proved semantic checker. Packing reduces source elaboration
and permits compact integer-only proof data. -/
def field (x offset width : ℕ) : ℕ := (x >>> offset) &&& ((1 <<< width)-1)
def fields (x count width : ℕ) : Array ℕ :=
  ((List.range count).map fun i => field x (i*width) width).toArray
def unpackClaim (x : ℕ) : PackedClaim :=
  let n := field x 0 5
  ⟨n,field x 5 5,field x 10 6,fields (x >>> 16) n 16⟩
def unpackCut (x : ℕ) : PackedCut :=
  ⟨field x 0 5,field x 5 16,field x 21 16,
    fields (x >>> 37) 16 5,fields (x >>> 117) 16 4,
    fields (x >>> 181) 16 4⟩
def unpackRef (x : ℕ) : GeneralRef :=
  ⟨field x 0 24,fields (x >>> 24) 16 4,
    x.testBit 88,if x.testBit 89 then some (unpackCut (x >>> 96)) else none,
    field x 90 6⟩
def unpackCutSpec (x : ℕ) : CutSpec :=
  ⟨unpackCut x,field x 245 6⟩
def unpackChoice (x : ℕ) : CachedFirstRule :=
  let t := field x 0 2
  let side := x.testBit 2
  let idx := field x 3 8
  let R := unpackRef (x >>> 11)
  if t=0 then .direct side R else if t=1 then .retained idx side R else .extra idx R

/-- Encoded rule header: 0 key, 1 phi, 2 reference,
3 class-branch, 4 rank-two, 5 zero. -/
def unpackRule (n : ℕ) (xs : List ℕ) : Rule :=
  let a := xs[1]!
  let b := xs[2]!
  let c := xs[3]!
  match xs[0]! with
  | 0 => .wordKey (fields a n 16) (field b 0 16) (field b 16 4)
  | 1 =>
    let l := field c 0 17
    let u := field c 17 17
    .phi (fields a n 16) (fields b l 16).toList (fields xs[4]! u 16).toList
  | 2 => .reference (unpackRef a)
  | 3 =>
    let count := field a 0 8
    let reps := field a 8 8
    let cls := field a 16 64
    let cuts := ((xs.drop 4).take count).map unpackCutSpec
    let choices := (((xs.drop 4).drop count).take reps).map unpackChoice
    .classFirst cuts.toArray
      ((fields b reps 8).map fun z => (field z 0 4,field z 4 4))
      (fields cls n 4) (fields c (n*n) 8) choices.toArray
  | 4 => .rankTwo
  | _ => .zero

def packedStep (prior : Array PackedClaim) (claim : ℕ) (data : List ℕ) : Bool :=
  let c := unpackClaim claim
  step prior c (unpackRule c.n data)

theorem packedStep_sound {prior : Array PackedClaim} {claim : ℕ} {data : List ℕ}
    (hp : ∀ q ∈ prior, q.Sound) (h : packedStep prior claim data = true) :
    (unpackClaim claim).Sound :=
  step_sound prior _ _ hp h

#print axioms packedStep_sound
end SelectionProjection.Certificate.ClassGeneral
