import PackedNoXYWide
import WideGroupCover
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral

/-- Padded blocks of 2^s group masks, with required representative bits
placed in each block's first lane. All blocks are checked in s shifts. -/
def wideBlockOrCheck (W required k s : ℕ) : Bool :=
  decide (required &&& spreadOr 256 s (W ||| wideTranspose W k)=required)

theorem wideBlockOrCheck_sound {W required k s l : ℕ}
    (h:wideBlockOrCheck W required k s=true)
    (hl:l+2^s≤2^k) (i j:Fin 16)
    (hr:required.testBit (256*l+16*i.val+j.val)=true) :
    ∃ a:ℕ,a<2^s ∧
      ((laneSlice W 256 (l+a)).testBit (16*i.val+j.val)=true ∨
       (laneSlice W 256 (l+a)).testBit (16*j.val+i.val)=true) := by
  simp only [wideBlockOrCheck,decide_eq_true_eq] at h
  have hh:=(and_eq_left_iff_bits _ _).mp h _ hr
  obtain ⟨a,ha,hbit⟩:=(spreadOr_bit _ _ _ _).mp hh
  refine ⟨a,ha,?_⟩
  have he:256*l+16*i.val+j.val+256*a=256*(l+a)+(16*i.val+j.val):=by omega
  rw [he,Nat.testBit_or,Bool.or_eq_true] at hbit
  have hij:16*i.val+j.val<256:=by have:=i.isLt;have:=j.isLt;omega
  have hji:16*j.val+i.val<256:=by have:=i.isLt;have:=j.isLt;omega
  rcases hbit with hbit|hbit
  · left
    simpa [laneSlice_bit,hij] using hbit
  · right
    have hl':l+a<2^k:=by omega
    have ht:=wideTranspose_lane hl' (laneSlice_bound W 256 (l+a)) (laneEq_slice W (l+a))
    have hh:=(ht (16*i.val+j.val) hij)
    rw [hbit] at hh
    have htrans:=transposeWord16_bit (laneSlice W 256 (l+a)) i j
    change (transposeWord16 (laneSlice W 256 (l+a))).testBit (16*i.val+j.val)=(laneSlice W 256 (l+a)).testBit (16*j.val+i.val) at htrans
    rw [htrans] at hh
    exact hh.symm

#print axioms wideBlockOrCheck_sound
end SelectionProjection.Certificate.WideGeneral
