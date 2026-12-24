import WideRect
import BenesRef
namespace SelectionProjection.Certificate

def wideShiftRight (W k d : ℕ) : ℕ :=
  (W>>>d) &&& repeatWord ((2^256-1)>>>d) 256 k

theorem laneEq_shiftRight {W w k l d : ℕ} (hl:l<2^k) (hb:w<2^256)
    (h:LaneEq W w l) : LaneEq (wideShiftRight W k d) (w>>>d) l := by
  have hconst : (2^256-1)>>>d<2^256 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hle : (2^256-1) / 2^d ≤ 2^256-1 := Nat.div_le_self _ _
    have hp:=Nat.two_pow_pos 256
    omega
  have hc := laneEq_const hconst hl
  intro i hi
  simp only [wideShiftRight,Nat.testBit_and,Nat.testBit_shiftRight,hc i hi,Nat.testBit_two_pow_sub_one]
  by_cases he:d+i<256
  · have h' := h (d+i) he
    rw [show d+(256*l+i)=256*l+(d+i) by omega,h']
    simp [he]
  · have hz : w.testBit (d+i)=false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [he,hz,Bool.and_false]

def wideSwap (W M k d : ℕ) : ℕ :=
  let T:=((wideShiftRight W k d)^^^W)&&&M
  W^^^T^^^wideShiftLeft T 256 k d

theorem wideSwap_lane {W w M m k l d : ℕ} (hl:l<2^k) (hb:w<2^256)
    (hw:LaneEq W w l) (hm:LaneEq M m l) :
    LaneEq (wideSwap W M k d) (swapMasked w m d) l := by
  unfold wideSwap swapMasked
  have hT:=laneEq_and (laneEq_xor (laneEq_shiftRight (d:=d) hl hb hw) hw) hm
  exact laneEq_xor (laneEq_xor hw hT) (laneEq_shiftLeft hl hT)

theorem swapMasked_bound {w m d width : ℕ} (hw:w<2^width)
    (hm:m<<<d<2^width) : swapMasked w m d<2^width := by
  let t:=((w>>>d)^^^w)&&&m
  have ht:t≤m := Nat.and_le_right
  have ht' : t<<<d≤m<<<d := by
    simp only [Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_right _ ht
  have hM:m≤m<<<d := by
    rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d)
  have htb:t<2^width := (ht.trans hM).trans_lt hm
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hw htb) (ht'.trans_lt hm)

theorem rectWord_bound (S T : ℕ) : rectWord S T<2^256 := by
  by_contra! h
  obtain ⟨i,hi,hb⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow h
  have hz:=rectWordList_high S T (List.finRange 16) i hi
  change (rectWord S T).testBit i=false at hz
  rw [hz] at hb
  contradiction

theorem stageRow_bound {S d : ℕ} (h:stageValid S d) :
    rectWord S 65535 <<< (16*d)<2^256 := by
  by_contra! hge
  obtain ⟨t,ht,hb⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow hge
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨hd,hbit⟩:=hb
  have hidx : t-16*d<256 := by
    by_contra! he
    rw [Nat.testBit_lt_two_pow ((rectWord_bound S 65535).trans_le
      (Nat.pow_le_pow_right (by decide) he))] at hbit
    contradiction
  let i : Fin 16:=⟨(t-16*d)/16,by omega⟩
  let j : Fin 16:=⟨(t-16*d)%16,by omega⟩
  have he:t-16*d=16*i.val+j.val := by dsimp [i,j];omega
  rw [he,rectWord_bit,Bool.and_eq_true] at hbit
  have hs : S.testBit i.val=true:=hbit.1
  have hi:=stageMap_bound h i
  simp [stageMap,hs] at hi
  omega

theorem stageCol_bound {S d : ℕ} (h:stageValid S d) :
    rectWord 65535 S <<< d<2^256 := by
  by_contra! hge
  obtain ⟨t,ht,hb⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow hge
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨hd,hbit⟩:=hb
  have hidx : t-d<256 := by
    by_contra! he
    rw [Nat.testBit_lt_two_pow ((rectWord_bound 65535 S).trans_le
      (Nat.pow_le_pow_right (by decide) he))] at hbit
    contradiction
  let i : Fin 16:=⟨(t-d)/16,by omega⟩
  let j : Fin 16:=⟨(t-d)%16,by omega⟩
  have he:t-d=16*i.val+j.val := by dsimp [i,j];omega
  rw [he,rectWord_bit,Bool.and_eq_true] at hbit
  have hs : S.testBit j.val=true:=hbit.2
  have hi:=stageMap_bound h j
  simp [stageMap,hs] at hi
  omega

theorem benesStage_bound {w S d : ℕ} (hw:w<2^256) (hs:stageValid S d) :
    benesStage w S d<2^256 :=
  swapMasked_bound (swapMasked_bound hw (stageCol_bound hs)) (stageRow_bound hs)

def wideStageDirect (W S k d : ℕ) : ℕ :=
  wideSwap (wideSwap W (wideRect (repeatWord 65535 256 k) S k) k d)
    (wideRect S (repeatWord 65535 256 k) k) k (16*d)

theorem wideStageDirect_lane {W w S s k l d : ℕ} (hl:l<2^k)
    (hb:w<2^256) (hv:stageValid s d) (hw:LaneEq W w l) (hs:LaneEq S s l) :
    LaneEq (wideStageDirect W S k d) (benesStage w s d) l := by
  unfold wideStageDirect benesStage
  have hc : LaneEq (repeatWord 65535 256 k) 65535 l := laneEq_const (by decide) hl
  apply wideSwap_lane hl (swapMasked_bound hb (stageCol_bound hv))
  · exact wideSwap_lane hl hb hw (wideRect_lane hl hc hs)
  · exact wideRect_lane hl hs hc

#print axioms wideStageDirect_lane
end SelectionProjection.Certificate
