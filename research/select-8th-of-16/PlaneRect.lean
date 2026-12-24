import PackLaneList
import PlaneRoute
namespace SelectionProjection.Certificate.WideGeneral

/-- Rectangles of vertex masks in bit-plane order: sixteen whole row
blocks, rather than one rectangle per group. -/
def planeRect (A B width:ℕ) : ℕ :=
  packLaneList (16*width) ((List.range 16).map fun i=>
    repeatWord (laneSlice A width i) width 4 &&& B)

theorem planeRect_bit {A B width l:ℕ} (hl:l<width) (i j:Fin 16) :
    (planeRect A B width).testBit (width*(16*i.val+j.val)+l)=
    (A.testBit (width*i.val+l) && B.testBit (width*j.val+l)) := by
  let f:=fun i:ℕ=>repeatWord (laneSlice A width i) width 4 &&& B
  have hL:((List.range 16).map f)[i.val]?=some (f i.val):=by
    simp [List.getElem?_map,List.getElem?_range,i.isLt]
  have hj:width*j.val+l<16*width:=by
    have h1:width*(j.val+1)≤width*16:=Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h1
    omega
  have hr:=congrArg (fun w:ℕ=>w.testBit (width*j.val+l))
    (packLaneList_at (width:=16*width) hL)
  change (laneSlice (planeRect A B width) (16*width) i.val).testBit (width*j.val+l)=_ at hr
  rw [laneSlice_bit,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at hr
  simp only [hj,decide_true,Bool.and_true] at hr
  have he:(16*width)*i.val+(width*j.val+l)=width*(16*i.val+j.val)+l:=by ring
  rw [he] at hr
  rw [hr]
  unfold f
  rw [Nat.testBit_and,repeatWord_bit (laneSlice_bound A width i.val)]
  have hm:(width*j.val+l)%width=l:=by
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt hl]
  rw [hm,laneSlice_bit]
  have hj':width*j.val+l<width*2^4:=by simpa [Nat.mul_comm] using hj
  have hj'':width*j.val+l<width*16:=by simpa [Nat.mul_comm] using hj
  simp [hj'',hl]

#print axioms planeRect_bit
end SelectionProjection.Certificate.WideGeneral
