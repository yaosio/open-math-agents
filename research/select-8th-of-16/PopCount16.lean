import PackedBlockProjection
import Mathlib.Data.Fintype.BigOperators
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def pop4 (m : ℕ) : ℕ := (0x4332322132212110 >>> (4*(m%16))) &&& 15

def bitCountRange (n m : ℕ) : ℕ := ∑ i ∈ Finset.range n, if m.testBit i then 1 else 0

theorem bitCountRange_countFin (n m:ℕ) :
    bitCountRange n m=countFin n (fun i=>m.testBit i.val) := by
  rw [countFin_eq,Finset.card_eq_sum_ones,Finset.sum_filter]
  unfold bitCountRange
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ=>if m.testBit i then 1 else 0) n).symm

theorem pop4_small : ∀ m:Fin 16,pop4 m.val=bitCountRange 4 m.val := by decide +kernel

theorem pop4_sound (m:ℕ) : pop4 m=bitCountRange 4 m := by
  have h:=pop4_small ⟨m%16,Nat.mod_lt _ (by decide)⟩
  change pop4 (m%16)=bitCountRange 4 (m%16) at h
  have he:pop4 (m%16)=pop4 m:=by simp [pop4,Nat.mod_mod]
  rw [he] at h
  rw [h]
  unfold bitCountRange
  apply Finset.sum_congr rfl
  intro i hi
  have hi':i<4:=Finset.mem_range.mp hi
  have hb : (m%16).testBit i=m.testBit i := by
    have hh:=Nat.testBit_mod_two_pow m 4 i
    simpa only [show (2^4:ℕ)=16 by decide,hi',decide_true,Bool.true_and] using hh
  rw [hb]

theorem bitCountRange_add (a b m:ℕ) :
    bitCountRange (a+b) m=bitCountRange a m+bitCountRange b (m>>>a) := by
  unfold bitCountRange
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.testBit_shiftRight]

def pop16 (m:ℕ) : ℕ := pop4 m+pop4 (m>>>4)+pop4 (m>>>8)+pop4 (m>>>12)

theorem pop16_sound (m:ℕ) : pop16 m=bitCountRange 16 m := by
  unfold pop16
  simp only [pop4_sound]
  rw [show (16:ℕ)=12+4 by decide,bitCountRange_add,
    show (12:ℕ)=8+4 by decide,bitCountRange_add,
    show (8:ℕ)=4+4 by decide,bitCountRange_add]

theorem pop16_cropped_sound {n:ℕ} (hn:n≤16) (m:ℕ) :
    pop16 (m&&&(2^n-1))=countFin n (fun i=>m.testBit i.val) := by
  rw [pop16_sound,←bitCountRange_countFin]
  have hzero (i:ℕ) (hi:n≤i) : (m&&&(2^n-1)).testBit i=false := by
    simp [Nat.testBit_and,Nat.testBit_two_pow_sub_one,not_lt.mpr hi]
  unfold bitCountRange
  rw [show (16:ℕ)=n+(16-n) by omega,Finset.sum_range_add]
  have hz : (∑ i ∈ range (16-n), if (m&&&(2^n-1)).testBit (n+i) then 1 else 0)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hzero (n+i) (by omega)]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  have hi':i<n:=Finset.mem_range.mp hi
  simp [Nat.testBit_and,Nat.testBit_two_pow_sub_one,hi']

#print axioms pop16_cropped_sound
end SelectionProjection.Certificate.WideGeneral
