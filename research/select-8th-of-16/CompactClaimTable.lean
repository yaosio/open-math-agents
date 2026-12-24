import GenericRunTable
import PlaneLinkedGroup
namespace SelectionProjection.Certificate.WideGeneral

/-- A naturally topologically numbered 16-key relation needs only the
120 possible strict upper-triangle bits. The row slices are contiguous. -/
def upperRows : List (ℕ×ℕ×ℕ) :=
  [(0,15,1),(15,14,18),(29,13,35),(42,12,52),(54,11,69),(65,10,86),
   (75,9,103),(84,8,120),(92,7,137),(99,6,154),(105,5,171),
   (110,4,188),(114,3,205),(117,2,222),(119,1,239)]

def upperDecodeAux (W:ℕ):List (ℕ×ℕ×ℕ)→ℕ
  | []=>0
  | (off,len,dst)::xs=>(laneSlice (W>>>off) len 0<<<dst)|||upperDecodeAux W xs

def upperDecode (W:ℕ):ℕ:=upperDecodeAux W upperRows

def planeUpperDecodeAux (W width:ℕ):List (ℕ×ℕ×ℕ)→ℕ
  | []=>0
  | (off,len,dst)::xs=>(planeField W width off len<<<(width*dst))|||planeUpperDecodeAux W width xs

def planeUpperDecode (W width:ℕ):ℕ:=planeUpperDecodeAux W width upperRows

theorem planeRowField_extract {W width l total off len dst:ℕ}
    (hl:l<width) (hsrc:off+len≤total) (hdst:dst+len≤total):
    planeWord (planeField W width off len<<<(width*dst)) width l total=
      laneSlice (planeWord W width l total>>>off) len 0<<<dst := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [planeWord_bit,Nat.testBit_shiftLeft,laneSlice_bit,Nat.mul_zero,Nat.zero_add,Nat.testBit_shiftRight]
  by_cases hi:i<total
  · simp only [hi,decide_true,Bool.true_and]
    by_cases hd:dst≤i
    · have hh:width*dst≤width*i+l:=by
        have h:=Nat.mul_le_mul_left width hd
        omega
      have hdiff:width*i+l-width*dst=width*(i-dst)+l:=by
        rw [Nat.mul_sub_left_distrib]
        have hm:=Nat.mul_le_mul_left width hd
        omega
      simp only [hh,hd,decide_true,Bool.true_and,hdiff,planeField,Nat.testBit_and,
        Nat.testBit_shiftRight,planeFull,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
      by_cases hb:i-dst<len
      · have hp:width*(i-dst)+l<width*len:=by
          have hm:=Nat.mul_le_mul_left width (show i-dst+1≤len by omega)
          rw [Nat.mul_succ] at hm
          omega
        have hs:off+(i-dst)<total:=by omega
        have he:width*off+(width*(i-dst)+l)=width*(off+(i-dst))+l:=by ring
        simp [hb,hp,hs,he]
      · have hp:width*len≤width*(i-dst)+l:=by
          have hm:=Nat.mul_le_mul_left width (show len≤i-dst by omega)
          omega
        simp [hb,not_lt.mpr hp]
    · have hh:width*i+l<width*dst:=by
        have hm:=Nat.mul_le_mul_left width (show i+1≤dst by omega)
        rw [Nat.mul_succ] at hm
        omega
      simp [hd,not_le.mpr hh]
  · simp only [hi,decide_false,Bool.false_and]
    by_cases h:dst≤i
    · have hh:¬i-dst<len:=by omega
      simp [h,hh]
    · simp [h]

theorem planeUpperDecodeAux_extract {W width l:ℕ} {xs:List (ℕ×ℕ×ℕ)}
    (hl:l<width) (h:∀ r∈xs,r.1+r.2.1≤256 ∧ r.2.2+r.2.1≤256):
    planeWord (planeUpperDecodeAux W width xs) width l 256=
      upperDecodeAux (planeWord W width l 256) xs := by
  induction xs with
  | nil=>simp [planeUpperDecodeAux,upperDecodeAux,planeWord_zero]
  | cons r xs ih=>
    rcases r with ⟨off,len,dst⟩
    have hh:=h (off,len,dst) List.mem_cons_self
    rw [planeUpperDecodeAux,upperDecodeAux,planeWord_or,
      planeRowField_extract hl hh.1 hh.2,ih (fun r hr=>h r (List.mem_cons_of_mem _ hr))]

theorem planeUpperDecode_extract {W width l:ℕ} (hl:l<width):
    planeWord (planeUpperDecode W width) width l 256=upperDecode (planeWord W width l 256) := by
  apply planeUpperDecodeAux_extract hl
  intro r hr
  simp [upperRows] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

structure CompactClaimTable where
  blocks : Array ℕ
  count : ℕ

def CompactClaimTable.raw (T:CompactClaimTable) (i:ℕ):ℕ :=
  laneSlice T.blocks[i/256]! 144 (i%256)

def CompactClaimTable.claim (T:CompactClaimTable) (i:ℕ):WordClaim :=
  let w:=T.raw i
  ⟨laneSlice (w>>>120) 5 0,laneSlice (w>>>125) 5 0,laneSlice (w>>>130) 5 0,upperDecode w⟩

def CompactClaimTable.record (T:CompactClaimTable) (i:ℕ):ℕ := T.raw i+2^144*i

theorem CompactClaimTable.record_bound {T:CompactClaimTable} {i:ℕ}
    (hi:i<2^32):T.record i<2^256 := by
  have hr: T.raw i<2^144:=laneSlice_bound _ _ _
  have hmul:2^144*(i+1)≤2^144*2^32:=Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ,←Nat.pow_add] at hmul
  have h:T.record i<2^(144+32):=by unfold record;omega
  exact h.trans (Nat.pow_lt_pow_right (by decide) (by decide : 144+32<256))

theorem CompactClaimTable.record_raw (T:CompactClaimTable) (i:ℕ):
    T.record i%2^144=T.raw i := by
  have hr:T.raw i<2^144:=laneSlice_bound _ _ _
  rw [CompactClaimTable.record,Nat.add_mod]
  simp only [Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  exact Nat.mod_eq_of_lt hr

theorem CompactClaimTable.record_id (T:CompactClaimTable) (i:ℕ):T.record i/2^144=i := by
  have hr:T.raw i<2^144:=laneSlice_bound _ _ _
  rw [CompactClaimTable.record,Nat.add_mul_div_left _ _ (Nat.two_pow_pos 144),Nat.div_eq_of_lt hr,Nat.zero_add]

theorem compactGather_record {T:CompactClaimTable} {R:RunTable}
    {A B C k l:ℕ} {coords route:Route}
    (hR:R.idsValid T.count=true) (hCount:T.count≤2^32)
    (hsize:R.size=2^k) (hA:R.packWith T.record 256=A)
    (hc:coordTransposeCheck k 8 coords=true)
    (hB:coordRouteWord A (k+8) coords=B)
    (hr:route.all (planeStageValid (2^k))=true)
    (hC:planeRoute B (2^k) 8 route=C) (hl:l<2^k):
    planeWord C (2^k) l 256=T.record (R.lookup (bitRouteMap route l)) := by
  have ht:bitRouteMap route l<2^k:=planeRoute_index_bound hl hr
  have htr:=coordTranspose_extract (W:=A) (l:=bitRouteMap route l) ht hc
  have hslice:=RunTable.packWith_slice (fun i hi=>CompactClaimTable.record_bound (T:=T) (hi.trans_le hCount))
    hR (j:=bitRouteMap route l) (by rw [hsize];exact ht)
  rw [hA] at hslice
  change planeWord (coordRouteWord A (k+8) coords) (2^k) (bitRouteMap route l) 256=
    laneSlice A 256 (bitRouteMap route l) at htr
  rw [hB,hslice] at htr
  calc
    planeWord C (2^k) l 256=planeWord B (2^k) (bitRouteMap route l) 256 := by
      apply Nat.eq_of_testBit_eq
      intro p
      by_cases hp:p<256
      · simp only [planeWord_bit,hp,decide_true,Bool.true_and]
        rw [←hC]
        exact planeRoute_bit (show p<2^8 from hp) hl hr
      · simp [planeWord_bit,hp]
    _=T.record (R.lookup (bitRouteMap route l)):=htr

#print axioms planeUpperDecode_extract
#print axioms compactGather_record
end SelectionProjection.Certificate.WideGeneral
