import RepeatWord
import FastRectFan
namespace SelectionProjection.Certificate

def LaneEq (W w l : ℕ) : Prop :=
  ∀ i<256,W.testBit (256*l+i)=w.testBit i

theorem laneEq_slice (W l : ℕ) : LaneEq W (laneSlice W 256 l) l := by
  intro i hi
  simp [laneSlice_bit,hi]

theorem laneEq_and {A a B b l : ℕ} (ha : LaneEq A a l) (hb : LaneEq B b l) :
    LaneEq (A&&&B) (a&&&b) l := by
  intro i hi
  simp only [Nat.testBit_and,ha i hi,hb i hi]

theorem laneEq_or {A a B b l : ℕ} (ha : LaneEq A a l) (hb : LaneEq B b l) :
    LaneEq (A|||B) (a|||b) l := by
  intro i hi
  simp only [Nat.testBit_or,ha i hi,hb i hi]

theorem laneEq_xor {A a B b l : ℕ} (ha : LaneEq A a l) (hb : LaneEq B b l) :
    LaneEq (A^^^B) (a^^^b) l := by
  intro i hi
  simp only [Nat.testBit_xor,ha i hi,hb i hi]

theorem laneEq_const {w k l : ℕ} (hb:w<2^256) (hl:l<2^k) :
    LaneEq (repeatWord w 256 k) w l := by
  intro i hi
  have he:=congrArg (fun z:ℕ=>z.testBit i) (repeatWord_slice hb hl)
  simpa [laneSlice_bit,hi] using he

theorem laneEq_shiftLeft {W w k l d : ℕ} (hl:l<2^k) (h : LaneEq W w l) :
    LaneEq (wideShiftLeft W 256 k d) (w<<<d) l := by
  intro i hi
  rw [wideShiftLeft_bit hl hi,Nat.testBit_shiftLeft,h (i-d) (by omega)]

def wideSpreadStep (W k a mask : ℕ) : ℕ :=
  (W ||| wideShiftLeft W 256 k (15*a)) &&& repeatWord mask 256 k

theorem wideSpreadStep_lane {W w k a mask l : ℕ} (hl:l<2^k) (hm:mask<2^256)
    (h : LaneEq W w l) : LaneEq (wideSpreadStep W k a mask) (spreadStep w a mask) l := by
  exact laneEq_and (laneEq_or h (laneEq_shiftLeft hl h)) (laneEq_const hm hl)

def wideSpread16 (S k : ℕ) : ℕ :=
  let a:=S &&& repeatWord 65535 256 k
  let b:=wideSpreadStep a k 8 0xff000000000000000000000000000000ff
  let c:=wideSpreadStep b k 4 0xf000000000000000f000000000000000f000000000000000f
  let d:=wideSpreadStep c k 2 0x300000003000000030000000300000003000000030000000300000003
  wideSpreadStep d k 1 0x1000100010001000100010001000100010001000100010001000100010001

theorem wideSpread16_lane {S s k l : ℕ} (hl:l<2^k) (h:LaneEq S s l) :
    LaneEq (wideSpread16 S k) (spread16 s) l := by
  unfold wideSpread16 spread16
  apply wideSpreadStep_lane hl (by decide)
  apply wideSpreadStep_lane hl (by decide)
  apply wideSpreadStep_lane hl (by decide)
  apply wideSpreadStep_lane hl (by decide)
  exact laneEq_and h (laneEq_const (by decide) hl)

def wideRowFan (w k a : ℕ) : ℕ := w ||| wideShiftLeft w 256 k a
def wideColFan (w k a : ℕ) : ℕ := w ||| wideShiftLeft w 256 k (16*a)

theorem wideRowFan_lane {W w k a l : ℕ} (hl:l<2^k) (h:LaneEq W w l) :
    LaneEq (wideRowFan W k a) (rowFan w a) l :=
  laneEq_or h (laneEq_shiftLeft hl h)
theorem wideColFan_lane {W w k a l : ℕ} (hl:l<2^k) (h:LaneEq W w l) :
    LaneEq (wideColFan W k a) (colFan w a) l :=
  laneEq_or h (laneEq_shiftLeft hl h)

def wideExpandRow16 (S k : ℕ) : ℕ :=
  wideRowFan (wideRowFan (wideRowFan (wideRowFan (wideSpread16 S k) k 1) k 2) k 4) k 8
def wideExpandCol16 (T k : ℕ) : ℕ :=
  wideColFan (wideColFan (wideColFan (wideColFan (T&&&repeatWord 65535 256 k) k 1) k 2) k 4) k 8

theorem wideExpandRow16_lane {S s k l : ℕ} (hl:l<2^k) (h:LaneEq S s l) :
    LaneEq (wideExpandRow16 S k) (expandRow16 s) l := by
  unfold wideExpandRow16 expandRow16
  apply wideRowFan_lane hl
  apply wideRowFan_lane hl
  apply wideRowFan_lane hl
  apply wideRowFan_lane hl
  exact wideSpread16_lane hl h

theorem wideExpandCol16_lane {T t k l : ℕ} (hl:l<2^k) (h:LaneEq T t l) :
    LaneEq (wideExpandCol16 T k) (expandCol16 t) l := by
  unfold wideExpandCol16 expandCol16
  apply wideColFan_lane hl
  apply wideColFan_lane hl
  apply wideColFan_lane hl
  apply wideColFan_lane hl
  exact laneEq_and h (laneEq_const (by decide) hl)

def wideRect (S T k : ℕ) : ℕ :=
  (wideExpandRow16 S k &&& wideExpandCol16 T k) &&& repeatWord (2^256-1) 256 k

theorem wideRect_lane {S T s t k l : ℕ} (hl:l<2^k)
    (hs:LaneEq S s l) (ht:LaneEq T t l) :
    LaneEq (wideRect S T k) (rectWord s t) l := by
  rw [←fastRect_eq]
  exact laneEq_and (laneEq_and (wideExpandRow16_lane hl hs) (wideExpandCol16_lane hl ht))
    (laneEq_const (by decide) hl)

#print axioms wideRect_lane
end SelectionProjection.Certificate
