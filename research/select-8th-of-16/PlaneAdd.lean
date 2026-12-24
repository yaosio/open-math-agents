import PlaneScalar
namespace SelectionProjection.Certificate.WideGeneral

/-- Ripple carry across bit planes; within a bitplane every record is
processed in parallel by one bitwise operation. -/
def planeAddAux (A B width carry:ℕ):ℕ→ℕ×ℕ
  | 0=>(0,carry)
  | n+1=>
    let r:=planeAddAux A B width carry n
    let a:=laneSlice A width n
    let b:=laneSlice B width n
    let s:=a^^^b^^^r.2
    let c:=(a&&&b)|||((a^^^b)&&&r.2)
    (r.1 ||| (s<<<(width*n)),c)

theorem planeAddAux_bound (A B width carry:ℕ) (hc:carry<2^width) (n:ℕ):
    (planeAddAux A B width carry n).1<2^(width*n) ∧
    (planeAddAux A B width carry n).2<2^width := by
  induction n with
  |zero=>simp [planeAddAux,hc]
  |succ n ih=>
    simp only [planeAddAux]
    have ha:=laneSlice_bound A width n
    have hb:=laneSlice_bound B width n
    have hsum:=Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha hb) ih.2
    constructor
    · rw [Nat.mul_succ]
      apply Nat.or_lt_two_pow
      · exact ih.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [Nat.shiftLeft_eq,Nat.pow_add]
        exact (Nat.mul_lt_mul_of_pos_right hsum (Nat.two_pow_pos _)).trans_eq (Nat.mul_comm _ _)
    · exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ hb) (Nat.and_lt_two_pow _ ih.2)

theorem planeWord_join_low {A B width l n:ℕ} (hl:l<width):
    planeWord (A|||B<<<(width*n)) width l n=planeWord A width l n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<n
  · simp only [planeWord_bit,Nat.testBit_or,Nat.testBit_shiftLeft,hi,decide_true,Bool.true_and]
    have h:width*i+l<width*n:=by
      have h1:=Nat.mul_le_mul_left width (show i+1≤n by omega)
      rw [Nat.mul_succ] at h1
      omega
    simp [not_le.mpr h]
  · simp [planeWord_bit,hi]

theorem planeJoin_high_bit {A B width l n:ℕ} (hl:l<width)
    (ha:A<2^(width*n)):
    (A|||B<<<(width*n)).testBit (width*n+l)=B.testBit l := by
  have hf:=Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (show width*n≤width*n+l by omega)))
  simp [Nat.testBit_or,Nat.testBit_shiftLeft,hf]

theorem planeAddAux_lane {A B width carry l:ℕ} (hl:l<width) (hc:carry<2^width) (n:ℕ):
    let r:=planeAddAux A B width carry n
    planeWord r.1 width l n+(if r.2.testBit l then 2^n else 0)=
    planeWord A width l n+planeWord B width l n+(if carry.testBit l then 1 else 0) := by
  induction n with
  |zero=>simp [planeAddAux,planeWord]
  |succ n ih=>
    let r:=planeAddAux A B width carry n
    let a:=laneSlice A width n
    let b:=laneSlice B width n
    let S:=a^^^b^^^r.2
    let C:=(a&&&b)|||((a^^^b)&&&r.2)
    change planeWord (r.1|||S<<<(width*n)) width l (n+1)+
      (if C.testBit l then 2^(n+1) else 0)=_
    have hR:=planeAddAux_bound A B width carry hc n
    rw [planeWord_succ_add,planeWord_join_low hl,planeJoin_high_bit hl hR.1,
      planeWord_succ_add,planeWord_succ_add,Nat.pow_succ,Nat.mul_two]
    have hi:planeWord r.1 width l n+(if r.2.testBit l then 2^n else 0)=
      planeWord A width l n+planeWord B width l n+(if carry.testBit l then 1 else 0):=ih
    simp only [S,C,a,b,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,laneSlice_bit,hl,decide_true,Bool.and_true]
    cases ha:A.testBit (width*n+l) <;>
      cases hb:B.testBit (width*n+l) <;>
      cases hr:r.2.testBit l <;> simp [ha,hb,hr] at hi ⊢ <;> omega

def planeAddCheck (A B C width n:ℕ):Bool :=
  decide ((planeAddAux A B width 0 n).1=C ∧ (planeAddAux A B width 0 n).2=0)

theorem planeAddCheck_sound {A B C width n l:ℕ} (hl:l<width)
    (h:planeAddCheck A B C width n=true):
    planeWord A width l n+planeWord B width l n=planeWord C width l n := by
  simp only [planeAddCheck,decide_eq_true_eq] at h
  have hh:=planeAddAux_lane (A:=A) (B:=B) (carry:=0) hl (Nat.two_pow_pos _) n
  dsimp only at hh
  rw [h.1,h.2] at hh
  simpa using hh.symm

#print axioms planeAddCheck_sound
end SelectionProjection.Certificate.WideGeneral
