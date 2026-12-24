import PackedNoXY
import WordPoset
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

def packedLeafNoCheck (n P k : ℕ) : Bool :=
  let T:=transposeWord16 P
  wordPoset (fun i:Fin n=>croppedRow n P i.val) &&
  allFin n (fun e=>
    let C:=croppedRow n P e.val ||| croppedRow n T e.val ||| 2^e.val
    if (2^n-1)&&&C=2^n-1 then decide (predCount (wordMatrix n P) e≠k)
    else true)

theorem packedLeafNoCheck_sound {n P k : ℕ} (h16:n≤16)
    (h:packedLeafNoCheck n P k=true) : leafNoCheck (wordMatrix n P) k=true := by
  simp only [packedLeafNoCheck,Bool.and_eq_true,allFin_iff] at h
  simp only [leafNoCheck,Bool.and_eq_true,allFin_iff,Bool.not_eq_true']
  refine ⟨wordPoset_sound (fun i j=>(croppedRow_bit h16 i j).symm) h.1,?_⟩
  intro e
  by_contra he
  have he' : (decide (predCount (wordMatrix n P) e=k) &&
      allFin n (fun i=>i==e || wordMatrix n P i e || wordMatrix n P e i))=true :=
    Bool.eq_true_of_not_eq_false he
  simp only [Bool.and_eq_true,decide_eq_true_eq,allFin_iff,Bool.or_eq_true,beq_iff_eq] at he'
  have hmask:(2^n-1)&&&(croppedRow n P e.val|||croppedRow n (transposeWord16 P) e.val|||2^e.val)=2^n-1:=by
    rw [and_eq_left_iff_bits]
    intro j hj
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hj
    let i:Fin n:=⟨j,hj⟩
    have hh:=he'.2 i
    change (croppedRow n P e.val|||croppedRow n (transposeWord16 P) e.val|||2^e.val).testBit i.val=true
    simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      croppedRow_bit h16 e i,transposeWord_eq_dual h16,dual]
    tauto
  have hh:=h.2 e
  simp [hmask,he'.1] at hh

def packedTwinCheck {n : ℕ} (P : ℕ) (i j : Fin n) : Bool :=
  decide (croppedRow n P i.val=croppedRow n P j.val ∧
    croppedRow n (transposeWord16 P) i.val=croppedRow n (transposeWord16 P) j.val)

theorem packedTwinCheck_sound {n P : ℕ} {i j:Fin n} (h16:n≤16)
    (h:packedTwinCheck P i j=true) : twinsB (wordMatrix n P) i j=true := by
  simp only [packedTwinCheck,decide_eq_true_eq] at h
  simp only [twinsB,allFin_iff,Bool.and_eq_true,beq_iff_eq]
  intro x
  constructor
  · have hh:=congrArg (fun w:ℕ=>w.testBit x.val) h.1
    simpa [croppedRow_bit h16 i x,croppedRow_bit h16 j x] using hh
  · have hh:=congrArg (fun w:ℕ=>w.testBit x.val) h.2
    simpa [croppedRow_bit h16 i x,croppedRow_bit h16 j x,transposeWord_eq_dual h16,dual] using hh

def packedUnionCoverageCheck {n : ℕ} (P k : ℕ)
    (words : List ℕ) (reps : List (Fin n × Fin n)) (cls : Fin n→Fin n) (cover : ℕ) : Bool :=
  let W:=unionGroupMasks words
  packedLeafNoCheck n P k &&
  allFin n (fun i=>packedTwinCheck P i (cls i)) &&
  reps.all (fun (i,j)=>decide (i≠j) &&
    (W.testBit (16*i.val+j.val) || W.testBit (16*j.val+i.val))) &&
  decide (coverageMask cls reps=cover) &&
  allFin n (fun i=>allFin n (fun j=>
    if i==j || wordMatrix n P i j || wordMatrix n P j i then true
    else cover.testBit (classCode cls i j)))

theorem packedUnionCoverageCheck_sound {n P k b : ℕ}
    {words : List ℕ} {reps : List (Fin n × Fin n)} {cls : Fin n→Fin n} {cover : ℕ}
    (h16:n≤16)
    (hw : ∀ w∈words, ∀ i j:Fin n,i≠j → w.testBit (16*i.val+j.val)=true →
      ∀ a t:Tree n, ¬ selectsWithin (.cmp i j a t) (rel (wordMatrix n P)) k (b+1))
    (h:packedUnionCoverageCheck P k words reps cls cover=true) :
    Hard (wordMatrix n P) k (b+1) := by
  apply wordUnionCoverageCheck_sound hw
  simp only [packedUnionCoverageCheck,wordUnionCoverageCheck,Bool.and_eq_true,allFin_iff] at *
  obtain ⟨⟨⟨⟨hl,hc⟩,hr⟩,hv⟩,hm⟩:=h
  exact ⟨⟨⟨⟨packedLeafNoCheck_sound h16 hl,fun i=>packedTwinCheck_sound h16 (hc i)⟩,hr⟩,hv⟩,hm⟩

#print axioms packedUnionCoverageCheck_sound
end SelectionProjection.Certificate.WideGeneral
