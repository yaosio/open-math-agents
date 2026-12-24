import CompactSegmentParent
namespace SelectionProjection.Certificate.WideGeneral

/-- Extract row and column vectors simultaneously in every bit-plane lane. -/
def planeRow (A width z:ℕ):ℕ:=planeField A width (16*z) 16
def planeColumn (A width z:ℕ):ℕ:=
  packLaneList width ((List.range 16).map fun i=>laneSlice A width (16*i+z))

theorem planeRow_bit {A width l:ℕ} (hl:l<width) (z j:Fin 16):
    (planeRow A width z.val).testBit (width*j.val+l)=
      A.testBit (width*(16*z.val+j.val)+l) := by
  have h:width*j.val+l<width*16:=by
    have hh:=Nat.mul_le_mul_left width (show j.val+1≤16 by omega)
    rw [Nat.mul_succ] at hh
    omega
  simp only [planeRow,planeField,Nat.testBit_and,Nat.testBit_shiftRight,planeFull,
    Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,h,decide_true,Bool.and_true]
  congr 1
  ring

theorem planeColumn_bit {A width l:ℕ} (hl:l<width) (i z:Fin 16):
    (planeColumn A width z.val).testBit (width*i.val+l)=
      A.testBit (width*(16*i.val+z.val)+l) := by
  let f:=fun i:ℕ=>laneSlice A width (16*i+z.val)
  have hh:((List.range 16).map f)[i.val]?=some (f i.val):=by simp [i.isLt]
  have he:=congrArg (fun v:ℕ=>v.testBit l) (packLaneList_at (width:=width) hh)
  change (laneSlice (planeColumn A width z.val) width i.val).testBit l=(f i.val&&&(2^width-1)).testBit l at he
  simpa [laneSlice_bit,hl,f,Nat.testBit_and,Nat.testBit_two_pow_sub_one] using he

/-- Boolean matrix multiplication in all lanes. Each intermediate key
contributes a rank-one rectangle, so the total is a union of 16
rectangles, not 4096 scalar triple checks per parent. -/
def planeBoolProductAux (A B width:ℕ):List (Fin 16)→ℕ
  | []=>0
  | z::zs=>planeRect (planeColumn A width z.val) (planeRow B width z.val) width|||
      planeBoolProductAux A B width zs

def planeBoolProduct (A B width:ℕ):ℕ:=
  planeBoolProductAux A B width (List.finRange 16)

theorem planeBoolProductAux_bit {A B width l:ℕ} (hl:l<width)
    (i j:Fin 16) (zs:List (Fin 16)):
    (planeBoolProductAux A B width zs).testBit (width*(16*i.val+j.val)+l)=true ↔
      ∃ z∈zs,A.testBit (width*(16*i.val+z.val)+l)=true ∧
        B.testBit (width*(16*z.val+j.val)+l)=true := by
  induction zs with
  | nil=>simp [planeBoolProductAux]
  | cons z zs ih=>
    rw [planeBoolProductAux,Nat.testBit_or,Bool.or_eq_true,planeRect_bit hl,
      planeColumn_bit hl,planeRow_bit hl,Bool.and_eq_true,ih]
    simp [List.mem_cons]

theorem planeBoolProduct_bit {A B width l:ℕ} (hl:l<width) (i j:Fin 16):
    (planeBoolProduct A B width).testBit (width*(16*i.val+j.val)+l)=true ↔
    ∃ z:Fin 16,A.testBit (width*(16*i.val+z.val)+l)=true ∧
      B.testBit (width*(16*z.val+j.val)+l)=true := by
  simp [planeBoolProduct,planeBoolProductAux_bit hl,List.mem_finRange]

#print axioms planeBoolProduct_bit
end SelectionProjection.Certificate.WideGeneral
