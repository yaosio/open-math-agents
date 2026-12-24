import WordRect
namespace SelectionProjection.Certificate

def layoutValid (a t : ℕ) : Bool := decide (t%(16*a)<a)
def layoutIndex (a t : ℕ) : ℕ := t/(16*a)*a+t%(16*a)
def layoutBit (a S t : ℕ) : Bool :=
  if layoutValid a t then S.testBit (layoutIndex a t) else false

def spreadStep (w a mask : ℕ) : ℕ := (w ||| (w<<<(15*a))) &&& mask

/-- A finite certificate about index routing, independent of the source
word. All the bit operations on a symbolic word are justified by this
lemma; the four small routing certificates can be checked once. -/
def spreadRouting (a t : ℕ) : Prop :=
  layoutValid a t=true →
    (layoutValid (2*a) t=true ∧ layoutIndex (2*a) t=layoutIndex a t ∧
      (decide (15*a≤t) && layoutValid (2*a) (t-15*a))=false) ∨
    (layoutValid (2*a) t=false ∧ 15*a≤t ∧
      layoutValid (2*a) (t-15*a)=true ∧
      layoutIndex (2*a) (t-15*a)=layoutIndex a t)

instance (a t : ℕ) : Decidable (spreadRouting a t) := by
  unfold spreadRouting
  infer_instance

theorem spreadStep_correct {w a mask S : ℕ}
    (hprev : ∀ t : Fin 256,w.testBit t.val=layoutBit (2*a) S t.val)
    (hmask : ∀ t : Fin 256,mask.testBit t.val=layoutValid a t.val)
    (hr : ∀ t : Fin 256,spreadRouting a t.val) (t : Fin 256) :
    (spreadStep w a mask).testBit t.val=layoutBit a S t.val := by
  rw [spreadStep,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,hmask t,hprev t]
  let v : Fin 256 := ⟨t.val-15*a,by omega⟩
  have hv : w.testBit (t.val-15*a)=layoutBit (2*a) S (t.val-15*a) := hprev v
  rw [hv]
  unfold layoutBit
  cases ht:layoutValid a t.val
  · simp [ht]
  · rcases hr t ht with ⟨ha,hi,hb⟩ | ⟨ha,hd,hb,hi⟩
    · have hzero : (decide (15*a≤t.val) &&
          (if layoutValid (2*a) (t.val-15*a) then S.testBit (layoutIndex (2*a) (t.val-15*a)) else false))=false := by
        cases he:decide (15*a≤t.val) <;> cases hf:layoutValid (2*a) (t.val-15*a) <;> simp_all
      rw [hzero]
      simp [ht,ha,hi]
    · simp [ht,ha,hd,hb,hi]

theorem spreadInit (S : ℕ) (t : Fin 256) :
    (S&&&65535).testBit t.val=layoutBit 16 S t.val := by
  have hlt:t.val<256:=t.isLt
  have he:(65535:ℕ)=2^16-1 := by decide
  rw [he,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  simp [layoutBit,layoutValid,layoutIndex,Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt]
  by_cases h:t.val<16 <;> simp [h]

def spread16 (S : ℕ) : ℕ :=
  let a:=S &&& 65535
  let b:=spreadStep a 8 0xff000000000000000000000000000000ff
  let c:=spreadStep b 4 0xf000000000000000f000000000000000f000000000000000f
  let d:=spreadStep c 2 0x300000003000000030000000300000003000000030000000300000003
  spreadStep d 1 0x1000100010001000100010001000100010001000100010001000100010001

set_option maxHeartbeats 100000000 in
theorem spread16_layout (S : ℕ) (t : Fin 256) :
    (spread16 S).testBit t.val=layoutBit 1 S t.val := by
  unfold spread16
  apply spreadStep_correct
  · intro t
    apply spreadStep_correct
    · intro t
      apply spreadStep_correct
      · intro t
        apply spreadStep_correct
        · exact spreadInit S
        · decide +kernel
        · decide +kernel
      · decide +kernel
      · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · decide +kernel

theorem spread16_bit (S : ℕ) (i j : Fin 16) :
    (spread16 S).testBit (16*i.val+j.val) = (decide (j=0) && S.testBit i.val) := by
  let t : Fin 256 := ⟨16*i.val+j.val,by omega⟩
  have h:=spread16_layout S t
  have hmod:(16*i.val+j.val)%16=j.val := by omega
  have hdiv:(16*i.val+j.val)/16=i.val := by omega
  change (spread16 S).testBit (16*i.val+j.val)=layoutBit 1 S (16*i.val+j.val) at h
  rw [h]
  simp only [layoutBit,layoutValid,layoutIndex,Nat.mul_one,Nat.one_mul,hmod,hdiv]
  by_cases hj:j=0
  · subst j
    simp
  · have hne:j.val≠0 := fun h=>hj (Fin.ext h)
    have hlt:¬j.val<1 := by omega
    simp [hj,hlt]

#print axioms spread16_bit
end SelectionProjection.Certificate
