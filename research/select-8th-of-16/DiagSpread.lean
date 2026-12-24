import WideRect
namespace SelectionProjection.Certificate.WideGeneral

def diagLayoutValid (a t : ℕ) : Bool := decide (t%(17*a)<a)
def diagLayoutIndex (a t : ℕ) : ℕ := t/(17*a)*a+t%(17*a)
def diagLayoutBit (a S t : ℕ) : Bool :=
  if diagLayoutValid a t then S.testBit (diagLayoutIndex a t) else false

def diagSpreadStep (w a mask : ℕ) : ℕ := (w ||| (w<<<(16*a))) &&& mask

/-- A finite certificate about index routing, independent of the source
word. All the bit operations on a symbolic word are justified by this
lemma; the four small routing certificates can be checked once. -/
def diagSpreadRouting (a t : ℕ) : Prop :=
  diagLayoutValid a t=true →
    (diagLayoutValid (2*a) t=true ∧ diagLayoutIndex (2*a) t=diagLayoutIndex a t ∧
      (decide (16*a≤t) && diagLayoutValid (2*a) (t-16*a))=false) ∨
    (diagLayoutValid (2*a) t=false ∧ 16*a≤t ∧
      diagLayoutValid (2*a) (t-16*a)=true ∧
      diagLayoutIndex (2*a) (t-16*a)=diagLayoutIndex a t)

instance (a t : ℕ) : Decidable (diagSpreadRouting a t) := by
  unfold diagSpreadRouting
  infer_instance

theorem diagSpreadStep_correct {w a mask S : ℕ}
    (hprev : ∀ t : Fin 256,w.testBit t.val=diagLayoutBit (2*a) S t.val)
    (hmask : ∀ t : Fin 256,mask.testBit t.val=diagLayoutValid a t.val)
    (hr : ∀ t : Fin 256,diagSpreadRouting a t.val) (t : Fin 256) :
    (diagSpreadStep w a mask).testBit t.val=diagLayoutBit a S t.val := by
  rw [diagSpreadStep,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,hmask t,hprev t]
  let v : Fin 256 := ⟨t.val-16*a,by omega⟩
  have hv : w.testBit (t.val-16*a)=diagLayoutBit (2*a) S (t.val-16*a) := hprev v
  rw [hv]
  unfold diagLayoutBit
  cases ht:diagLayoutValid a t.val
  · simp [ht]
  · rcases hr t ht with ⟨ha,hi,hb⟩ | ⟨ha,hd,hb,hi⟩
    · have hzero : (decide (16*a≤t.val) &&
          (if diagLayoutValid (2*a) (t.val-16*a) then S.testBit (diagLayoutIndex (2*a) (t.val-16*a)) else false))=false := by
        cases he:decide (16*a≤t.val) <;> cases hf:diagLayoutValid (2*a) (t.val-16*a) <;> simp_all
      rw [hzero]
      simp [ht,ha,hi]
    · simp [ht,ha,hd,hb,hi]

theorem diagSpreadInit (S : ℕ) (t : Fin 256) :
    (S&&&65535).testBit t.val=diagLayoutBit 16 S t.val := by
  have hlt:t.val<272:=t.isLt.trans (by decide)
  have he:(65535:ℕ)=2^16-1 := by decide
  rw [he,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  simp [diagLayoutBit,diagLayoutValid,diagLayoutIndex,Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt]
  by_cases h:t.val<16 <;> simp [h]

def diagSpread16 (S : ℕ) : ℕ :=
  let a:=S &&& 65535
  let b:=diagSpreadStep a 8 0xff00000000000000000000000000000000ff
  let c:=diagSpreadStep b 4 0xf0000000000000000f0000000000000000f0000000000000000f
  let d:=diagSpreadStep c 2 0xc0000000300000000c0000000300000000c0000000300000000c00000003
  diagSpreadStep d 1 0x8000400020001000080004000200010000800040002000100008000400020001

set_option maxHeartbeats 100000000 in
theorem diagSpread16_layout (S : ℕ) (t : Fin 256) :
    (diagSpread16 S).testBit t.val=diagLayoutBit 1 S t.val := by
  unfold diagSpread16
  apply diagSpreadStep_correct
  · intro t
    apply diagSpreadStep_correct
    · intro t
      apply diagSpreadStep_correct
      · intro t
        apply diagSpreadStep_correct
        · exact diagSpreadInit S
        · decide +kernel
        · decide +kernel
      · decide +kernel
      · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

theorem diagSpread16_bit (S : ℕ) (i j : Fin 16) :
    (diagSpread16 S).testBit (16*i.val+j.val)=(S.testBit i.val && decide (i=j)) := by
  let t : Fin 256:=⟨16*i.val+j.val,by omega⟩
  have h:=diagSpread16_layout S t
  change (diagSpread16 S).testBit (16*i.val+j.val)=diagLayoutBit 1 S (16*i.val+j.val) at h
  rw [h]
  unfold diagLayoutBit diagLayoutValid diagLayoutIndex
  simp only [Nat.mul_one,Nat.one_mul]
  by_cases he:i=j
  · subst j
    have hd:(16*i.val+i.val)/17=i.val:=by omega
    have hm:(16*i.val+i.val)%17=0:=by omega
    simp [hd,hm]
  · have hv:i.val≠j.val:=fun h=>he (Fin.ext h)
    have hlt:¬(16*i.val+j.val)%17<1:=by omega
    simp [he,hlt]

def wideDiagSpreadStep (W k a mask : ℕ) : ℕ :=
  (W ||| wideShiftLeft W 256 k (16*a)) &&& repeatWord mask 256 k

theorem wideDiagSpreadStep_lane {W w k a mask l : ℕ} (hl:l<2^k) (hm:mask<2^256)
    (h : LaneEq W w l) : LaneEq (wideDiagSpreadStep W k a mask) (diagSpreadStep w a mask) l := by
  exact laneEq_and (laneEq_or h (laneEq_shiftLeft hl h)) (laneEq_const hm hl)

def wideDiagSpread (S k : ℕ) : ℕ :=
  let a:=S&&&repeatWord 65535 256 k
  let b:=wideDiagSpreadStep a k 8 0xff00000000000000000000000000000000ff
  let c:=wideDiagSpreadStep b k 4 0xf0000000000000000f0000000000000000f0000000000000000f
  let d:=wideDiagSpreadStep c k 2 0xc0000000300000000c0000000300000000c0000000300000000c00000003
  wideDiagSpreadStep d k 1 0x8000400020001000080004000200010000800040002000100008000400020001

theorem wideDiagSpread_lane {S s k l : ℕ} (hl:l<2^k) (h:LaneEq S s l) :
    LaneEq (wideDiagSpread S k) (diagSpread16 s) l := by
  unfold wideDiagSpread diagSpread16
  repeat apply wideDiagSpreadStep_lane hl (by decide)
  exact laneEq_and h (laneEq_const (by decide) hl)

#print axioms diagSpread16_bit
#print axioms wideDiagSpread_lane
end SelectionProjection.Certificate.WideGeneral
