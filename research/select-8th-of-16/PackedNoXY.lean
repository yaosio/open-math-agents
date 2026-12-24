import FastBlockZeroCut
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def croppedRow (n P i : ℕ) : ℕ := wordRow P i &&& (2^n-1)

theorem croppedRow_bit {n P : ℕ} (h16:n≤16) (i j:Fin n) :
    (croppedRow n P i.val).testBit j.val=wordMatrix n P i j := by
  unfold croppedRow wordRow wordMatrix
  rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
  have hh:∀ a:Fin 16,(65535:ℕ).testBit a.val=true:=by decide +kernel
  simp [i.isLt,j.isLt,hh ⟨j.val,j.isLt.trans_le h16⟩]

theorem croppedRow_subset {n P U : ℕ} (h16:n≤16) (i:Fin n) :
    croppedRow n P i.val&&&U=croppedRow n P i.val ↔
      ∀ j:Fin n,wordMatrix n P i j=true → U.testBit j.val=true := by
  rw [and_eq_left_iff_bits]
  constructor
  · intro h j hj
    exact h j.val (by rwa [croppedRow_bit h16 i j])
  · intro h j hj
    have hjn:j<n:=by
      simp only [croppedRow,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true,decide_eq_true_eq] at hj
      exact hj.2
    exact h ⟨j,hjn⟩ (by rwa [croppedRow_bit h16 i ⟨j,hjn⟩] at hj)

def packedNoXYCheck {n m : ℕ} (P : ℕ) (C : CutData n m) : Bool :=
  let T:=transposeWord16 P
  allFin n (fun i=>
    (!C.d.testBit i.val || decide (croppedRow n P i.val&&&C.u≠croppedRow n P i.val)) &&
    (!C.u.testBit i.val || decide (croppedRow n T i.val&&&C.d≠croppedRow n T i.val)))

theorem packedNoXYCheck_sound {n m P : ℕ} {C : CutData n m} (h16:n≤16)
    (h:packedNoXYCheck P C=true) :
    ∀ i:Fin n,C.xB (wordMatrix n P) i=false ∧ C.yB (wordMatrix n P) i=false := by
  simp only [packedNoXYCheck,allFin_iff,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at h
  intro i
  obtain ⟨hx,hy⟩:=h i
  constructor
  · cases he:C.xB (wordMatrix n P) i with
    | false=>rfl
    | true=>
      simp only [CutData.xB,Bool.and_eq_true,allFin_iff,Bool.or_eq_true,Bool.not_eq_true'] at he
      rcases hx with h0|h0
      · simp [he.1] at h0
      · apply False.elim
        apply h0
        apply (croppedRow_subset h16 i).mpr
        intro j hj
        simpa [hj] using he.2 j
  · cases he:C.yB (wordMatrix n P) i with
    | false=>rfl
    | true=>
      simp only [CutData.yB,Bool.and_eq_true,allFin_iff,Bool.or_eq_true,Bool.not_eq_true'] at he
      rcases hy with h0|h0
      · simp [he.1] at h0
      · apply False.elim
        apply h0
        apply (croppedRow_subset h16 i).mpr
        intro j hj
        rw [transposeWord_eq_dual h16] at hj
        simp only [dual] at hj
        simpa [hj] using he.2 j

#print axioms packedNoXYCheck_sound
end SelectionProjection.Certificate.WideGeneral
