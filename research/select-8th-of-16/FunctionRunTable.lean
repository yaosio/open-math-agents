import PlaneBatchGroup
import WideScalarCheck
namespace SelectionProjection.Certificate.WideGeneral

/-- Immutable global claim table. Each 288-bit raw record carries relation,
size, rank and budget. Identity is its exact table index. -/
structure FunctionClaimTable where
  blocks : ℕ→ℕ
  count : ℕ

def FunctionClaimTable.raw (T:FunctionClaimTable) (i:ℕ) : ℕ :=
  laneSlice (T.blocks (i/64)) 288 (i%64)

def FunctionClaimTable.claim (T:FunctionClaimTable) (i:ℕ):WordClaim :=
  let w:=T.raw i
  ⟨laneSlice w 8 32,laneSlice w 8 33,laneSlice w 8 34,laneSlice w 256 0⟩

def FunctionClaimTable.record (T:FunctionClaimTable) (i:ℕ):ℕ :=
  T.raw i+2^288*i

theorem FunctionClaimTable.record_bound (T:FunctionClaimTable) {i:ℕ} (hi:i<2^32) :
    T.record i<2^512 := by
  have hr:=laneSlice_bound (T.blocks (i/64)) 288 (i%64)
  change T.raw i<2^288 at hr
  unfold FunctionClaimTable.record
  have hmul:2^288*(i+1)≤2^288*2^32:=Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ,←Nat.pow_add] at hmul
  have h1:T.raw i+2^288*i<2^(288+32):=by omega
  exact h1.trans (Nat.pow_lt_pow_right (by decide) (by decide : 288+32<512))

theorem FunctionClaimTable.record_id (T:FunctionClaimTable) (i:ℕ) :
    T.record i/2^288=i := by
  have hr:=laneSlice_bound (T.blocks (i/64)) 288 (i%64)
  change T.raw i<2^288 at hr
  rw [FunctionClaimTable.record,Nat.add_mul_div_left _ _ (Nat.two_pow_pos 288),Nat.div_eq_of_lt hr,Nat.zero_add]

theorem FunctionClaimTable.record_raw (T:FunctionClaimTable) (i:ℕ) :
    T.record i%2^288=T.raw i := by
  have hr:=laneSlice_bound (T.blocks (i/64)) 288 (i%64)
  change T.raw i<2^288 at hr
  rw [FunctionClaimTable.record,Nat.add_mod]
  simp [Nat.mod_eq_of_lt hr]

/-- The run tree contains only IDs and multiplicities, never duplicated
claim data. Its leaves repeat one global claim record in a power-of-two run. -/
inductive FunctionRunTable where
  | run (id log:ℕ)
  | join (left right:FunctionRunTable)

def FunctionRunTable.size : FunctionRunTable→ℕ
  | .run _ log=>2^log
  | .join a b=>a.size+b.size

def FunctionRunTable.lookup : FunctionRunTable→ℕ→ℕ
  | .run i _,_=>i
  | .join a b,j=>if j<a.size then a.lookup j else b.lookup (j-a.size)

def FunctionRunTable.valid (T:FunctionClaimTable) : FunctionRunTable→Bool
  | .run i _=>decide (i<T.count ∧ i<2^32)
  | .join a b=>a.valid T && b.valid T

def FunctionRunTable.pack (T:FunctionClaimTable) : FunctionRunTable→ℕ
  | .run i log=>repeatWord (T.record i) 512 log
  | .join a b=>a.pack T ||| (b.pack T<<<(512*a.size))

theorem functionRepeatWord_bound' {x w:ℕ} (hx:x<2^w) (k:ℕ) :
    repeatWord x w k<2^(w*2^k) := by
  by_contra! h
  obtain ⟨i,hi,hb⟩:=Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [repeatWord_bit hx,not_lt.mpr hi] at hb

theorem FunctionRunTable.pack_bound {T:FunctionClaimTable} {R:FunctionRunTable}
    (h:R.valid T=true) : R.pack T<2^(512*R.size) := by
  induction R with
  | run i log=>
    simp only [valid,decide_eq_true_eq] at h
    exact functionRepeatWord_bound' (T.record_bound h.2) log
  | join a b ihA ihB =>
    simp only [valid,Bool.and_eq_true] at h
    have ha:=ihA h.1;have hb:=ihB h.2
    simp only [pack,size]
    have hE:(512:ℕ)*(a.size+b.size)=512*a.size+512*b.size:=by ring
    rw [hE]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]
      exact ha.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.shiftLeft_eq,Nat.pow_add]
      exact (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)).trans_eq (Nat.mul_comm _ _)

theorem function_join_slice_left {A B w L i:ℕ} (hi:i<L) :
    laneSlice (A|||B<<<(w*L)) w i=laneSlice A w i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [laneSlice_bit,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases hj:j<w
  · have h0:w*i+j<w*L:=by
      have h1:=Nat.mul_le_mul_left w (show i+1≤L by omega)
      rw [Nat.mul_succ] at h1
      omega
    simp [hj,not_le.mpr h0]
  · simp [hj]

theorem function_join_slice_right {A B w L i:ℕ} (hA:A<2^(w*L)) :
    laneSlice (A|||B<<<(w*L)) w (L+i)=laneSlice B w i := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [laneSlice_bit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.mul_add]
  have hge:w*L≤w*L+w*i+j:=by omega
  have hA':A.testBit (w*L+w*i+j)=false:=
    Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by decide) hge))
  have he:w*L+w*i+j-w*L=w*i+j:=by omega
  simp [hge,hA',he]

theorem FunctionRunTable.pack_slice {T:FunctionClaimTable} {R:FunctionRunTable} {j:ℕ}
    (h:R.valid T=true) (hj:j<R.size):
    laneSlice (R.pack T) 512 j=T.record (R.lookup j) := by
  induction R generalizing j with
  | run i log=>
    simp only [valid,decide_eq_true_eq] at h
    exact repeatWord_slice (T.record_bound h.2) hj
  | join a b ihA ihB=>
    simp only [valid,Bool.and_eq_true] at h
    simp only [pack,lookup]
    by_cases hi:j<a.size
    · rw [if_pos hi,function_join_slice_left hi]
      exact ihA h.1 hi
    · rw [if_neg hi]
      have he:j=a.size+(j-a.size):=by omega
      conv_lhs=>rw [he,function_join_slice_right (pack_bound h.1)]
      exact ihB h.2 (by have hh:=hj; simp only [size] at hh; omega)

theorem FunctionRunTable.lookup_bound {T:FunctionClaimTable} {R:FunctionRunTable} {j:ℕ}
    (h:R.valid T=true) (hj:j<R.size):
    R.lookup j<T.count ∧ R.lookup j<2^32 := by
  induction R generalizing j with
  | run i log=>exact of_decide_eq_true h
  | join a b ihA ihB=>
    simp only [valid,Bool.and_eq_true] at h
    simp only [lookup]
    split
    · exact ihA h.1 (by assumption)
    · exact ihB h.2 (by have hh:=hj; simp only [size] at hh; omega)

#print axioms FunctionRunTable.pack_slice
#print axioms FunctionRunTable.lookup_bound
end SelectionProjection.Certificate.WideGeneral
