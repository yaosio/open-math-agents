import NeededCachedLedger
namespace SelectionProjection.Certificate.WideGeneral

def readField (w off width : ℕ) : ℕ := (w>>>off)&&&(2^width-1)

def seedParent (w:ℕ) : ℕ := readField w 0 24
def seedRef (w:ℕ) : ℕ := readField w 24 24
def seedCut (w:ℕ) : ℕ := readField w 48 24
def seedReverse (w:ℕ) : Bool := w.testBit 72

def seedStrides : Array ℕ := #[8,4,2,1,2,4,8]

/-- Each Benes stage has eight low switches, not sixteen. Decode the
compact switch byte to its actual vertex mask. -/
def expandSwitch (d code : ℕ) : ℕ :=
  let lows:=(List.range 16).filter (fun i=>decide (i&&&d=0))
  (List.range lows.length).foldl (fun a i=>
    if code.testBit i then a|||2^(lows[i]!) else a) 0

def seedSwitch (w j : ℕ) : ℕ :=
  expandSwitch seedStrides[j]! (readField w (73+8*j) 8)

def seedRepCount (w:ℕ) : ℕ := readField w 129 7

def seedRepCode (w j : ℕ) : ℕ := readField w (136+8*j) 8

def seedReps (w : ℕ) : List (ℕ×ℕ) :=
  (List.range (seedRepCount w)).map fun i=>
    (readField (seedRepCode w i) 0 4,readField (seedRepCode w i) 4 4)

def seedCover (w : ℕ) : ℕ :=
  (seedReps w).foldl (fun z (i,j)=>z|||2^(16*i+j)) 0

local instance : Inhabited WordClaim := ⟨⟨0,0,0,0⟩⟩
local instance : Inhabited WordCut := ⟨⟨default,0,0,0⟩⟩

def seedLane (claims : Array WordClaim) (cuts : Array WordCut) (w : ℕ) : LaneRecord :=
  let p:=claims[seedParent w]!
  let q:=claims[seedRef w]!
  let G:=cuts[seedCut w]!
  ⟨p.word,q.oriented (seedReverse w),G.kept,2^G.cut.m-1,G.extra,seedCover w⟩

def seedRoutes (ws : List ℕ) : DirectRoute :=
  (List.range 7).map fun j=>(seedStrides[j]!,packLaneList 256 (ws.map fun w=>seedSwitch w j))

def seedCache (log : ℕ) (claims : Array WordClaim) (cuts : Array WordCut)
    (ws : List ℕ) : CachedWideBatch :=
  let lanes:=(ws.map (seedLane claims cuts)).toArray
  let routes:=seedRoutes ws
  let Q:=packLaneList 256 (lanes.toList.map LaneRecord.Q)
  makeCache log routes (wideRouteDirect Q log routes) lanes

/-- Prove record bounds once, and avoid recomputing all wide data slices
when the lane data was itself used to construct the batch. -/
theorem makeNeededCache_sound {log : ℕ} {routes : DirectRoute} {renamed : ℕ}
    {lanes : Array LaneRecord}
    (hb:neededCheck (makeCache log routes renamed lanes).base=true)
    (hl:lanes.toList.all (fun a=>decide a.bounded)=true) :
    neededCacheCheck (makeCache log routes renamed lanes)=true := by
  simp only [neededCacheCheck,Bool.and_eq_true,allNat_iff,LaneRecord.check,decide_eq_true_eq]
  refine ⟨hb,?_⟩
  intro i
  let a:=lanes[i.val]!
  have hi:i.val<lanes.size:=i.isLt
  have ha:lanes[i.val]?=some a := by
    rw [Array.getElem?_eq_some_iff]
    exact ⟨hi,by simp [a,hi]⟩
  have hm:a∈lanes:=Array.mem_iff_getElem?.mpr ⟨i.val,ha⟩
  have hbounds : ∀ a∈lanes.toList,a.bounded := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hl
  obtain ⟨bP,bQ,bS,bT,bE,bC⟩:=hbounds a (by simpa using hm)
  have hlist : lanes.toList[i.val]?=some a := by simpa using ha
  have select (f : LaneRecord → ℕ) : (lanes.toList.map f)[i.val]?=some (f a) := by
    simp only [List.getElem?_map,hlist,Option.map_some]
  exact ⟨(packLaneList_at_bound (select LaneRecord.P) bP).symm,
    (packLaneList_at_bound (select LaneRecord.Q) bQ).symm,
    (packLaneList_at_bound (select LaneRecord.kept) bS).symm,
    (packLaneList_at_bound (select LaneRecord.target) bT).symm,
    (packLaneList_at_bound (select LaneRecord.extra) bE).symm,
    (packLaneList_at_bound (select LaneRecord.cover) bC).symm⟩

#print axioms makeNeededCache_sound
end SelectionProjection.Certificate.WideGeneral
