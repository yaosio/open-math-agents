import FastRect
namespace SelectionProjection.Certificate

def cellBit (v : ℕ→Bool) (idx : ℕ→ℕ) (S t : ℕ) : Bool :=
  if v t then S.testBit (idx t) else false

def copyRouting (d : ℕ) (v w : ℕ→Bool) (idx next : ℕ→ℕ) (t : ℕ) : Prop :=
  (v t=true → w t=true ∧ idx t=next t) ∧
  (d≤t ∧ v (t-d)=true → w t=true ∧ idx (t-d)=next t) ∧
  (w t=true → v t=true ∨ (d≤t ∧ v (t-d)=true))

instance (d : ℕ) (v w : ℕ→Bool) (idx next : ℕ→ℕ) (t : ℕ) :
    Decidable (copyRouting d v w idx next t) := by
  unfold copyRouting
  infer_instance

theorem copyStep_correct {W S d : ℕ} {v w : ℕ→Bool} {idx next : ℕ→ℕ}
    (hprev : ∀ t : Fin 256,W.testBit t.val=cellBit v idx S t.val)
    (hr : ∀ t : Fin 256,copyRouting d v w idx next t.val) (t : Fin 256) :
    (W ||| (W<<<d)).testBit t.val=cellBit w next S t.val := by
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,hprev t]
  let u : Fin 256 := ⟨t.val-d,by omega⟩
  have hu : W.testBit (t.val-d)=cellBit v idx S (t.val-d) := hprev u
  rw [hu]
  unfold cellBit
  obtain ⟨h1,h2,h3⟩:=hr t
  by_cases hd:d≤t.val <;>
    cases ha:v t.val <;> cases hb:v (t.val-d) <;> cases he:w t.val <;>
    simp_all

def rowBand (a t : ℕ) : Bool := decide (t%16<a)
def colBand (a t : ℕ) : Bool := decide (t/16<a)
def rowIdx (t : ℕ) : ℕ := t/16
def colIdx (t : ℕ) : ℕ := t%16

def rowFan (w a : ℕ) : ℕ := w ||| (w<<<a)
def colFan (w a : ℕ) : ℕ := w ||| (w<<<(16*a))

def expandRow16 (S : ℕ) : ℕ := rowFan (rowFan (rowFan (rowFan (spread16 S) 1) 2) 4) 8
def expandCol16 (T : ℕ) : ℕ := colFan (colFan (colFan (colFan (T&&&65535) 1) 2) 4) 8

theorem rowFanInit (S : ℕ) (t : Fin 256) :
    (spread16 S).testBit t.val=cellBit (rowBand 1) rowIdx S t.val := by
  rw [spread16_layout]
  unfold cellBit rowBand rowIdx layoutBit layoutValid layoutIndex
  simp only [Nat.mul_one,Nat.one_mul]
  by_cases h:t.val%16<1
  · have hz:t.val%16=0 := by omega
    simp [h,hz]
  · simp [h]

theorem colFanInit (T : ℕ) (t : Fin 256) :
    (T&&&65535).testBit t.val=cellBit (colBand 1) colIdx T t.val := by
  have he:(65535:ℕ)=(2:ℕ)^16-1:=by decide
  rw [he,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  unfold cellBit colBand colIdx
  by_cases h:t.val<16
  · have hd:t.val/16<1:=by omega
    simp [h,hd,Nat.mod_eq_of_lt h]
  · have hd:¬t.val/16<1:=by omega
    simp [h,hd]

set_option maxHeartbeats 100000000 in
theorem expandRow16_cell (S : ℕ) (t : Fin 256) :
    (expandRow16 S).testBit t.val=cellBit (rowBand 16) rowIdx S t.val := by
  unfold expandRow16 rowFan
  apply copyStep_correct (v:=rowBand 8) (idx:=rowIdx)
  · intro t
    apply copyStep_correct (v:=rowBand 4) (idx:=rowIdx)
    · intro t
      apply copyStep_correct (v:=rowBand 2) (idx:=rowIdx)
      · intro t
        apply copyStep_correct (v:=rowBand 1) (idx:=rowIdx)
        · exact rowFanInit S
        · decide +kernel
      · decide +kernel
    · decide +kernel
  · decide +kernel

set_option maxHeartbeats 100000000 in
theorem expandCol16_cell (T : ℕ) (t : Fin 256) :
    (expandCol16 T).testBit t.val=cellBit (colBand 16) colIdx T t.val := by
  unfold expandCol16 colFan
  apply copyStep_correct (v:=colBand 8) (idx:=colIdx)
  · intro t
    apply copyStep_correct (v:=colBand 4) (idx:=colIdx)
    · intro t
      apply copyStep_correct (v:=colBand 2) (idx:=colIdx)
      · intro t
        apply copyStep_correct (v:=colBand 1) (idx:=colIdx)
        · exact colFanInit T
        · decide +kernel
      · decide +kernel
    · decide +kernel
  · decide +kernel

def fastRect (S T : ℕ) : ℕ := (expandRow16 S &&& expandCol16 T) &&& (2^256-1)

theorem fastRect_bit (S T : ℕ) (i j : Fin 16) :
    (fastRect S T).testBit (16*i.val+j.val)=(S.testBit i.val && T.testBit j.val) := by
  let t : Fin 256 := ⟨16*i.val+j.val,by omega⟩
  have hm : (16*i.val+j.val)%16=j.val := by omega
  have hd : (16*i.val+j.val)/16=i.val := by omega
  have ht : 16*i.val+j.val<256 := t.isLt
  have hrow:=expandRow16_cell S t
  have hcol:=expandCol16_cell T t
  change (expandRow16 S).testBit (16*i.val+j.val)=cellBit (rowBand 16) rowIdx S (16*i.val+j.val) at hrow
  change (expandCol16 T).testBit (16*i.val+j.val)=cellBit (colBand 16) colIdx T (16*i.val+j.val) at hcol
  simp only [fastRect,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hrow,hcol,cellBit,rowBand,colBand,rowIdx,colIdx,hm,hd]
  simp [ht,i.isLt,j.isLt]

theorem rectWordList_high (S T : ℕ) (xs : List (Fin 16)) (i : ℕ) (hi : 256≤i) :
    (rectWordList S T xs).testBit i=false := by
  induction xs with
  | nil => simp [rectWordList]
  | cons x xs ih =>
    unfold rectWordList
    split
    · rw [Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_and]
      have hb : 16≤i-16*x.val := by omega
      have hz : (65535:ℕ).testBit (i-16*x.val)=false :=
        Nat.testBit_lt_two_pow ((show 65535<(2:ℕ)^16 by decide).trans_le (Nat.pow_le_pow_right (by decide) hb))
      simp [hz]
    · exact ih

theorem fastRect_eq (S T : ℕ) : fastRect S T=rectWord S T := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<256
  · let a : Fin 16 := ⟨i/16,by omega⟩
    let b : Fin 16 := ⟨i%16,by omega⟩
    have he : i=16*a.val+b.val := by dsimp [a,b];omega
    rw [he,fastRect_bit,rectWord_bit]
  · have h:256≤i:=by omega
    rw [rectWord,rectWordList_high S T _ _ h]
    simp only [fastRect,Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi,decide_false,Bool.and_false]

#print axioms fastRect_eq
end SelectionProjection.Certificate
