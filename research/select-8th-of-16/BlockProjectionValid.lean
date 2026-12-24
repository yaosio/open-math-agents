import BlockProjectionCheck
import AdditionalProjectionBlocks
namespace SelectionProjection.Certificate
open Finset

def BlockProjectionValid {n m : ℕ} (P : Matrix n) (C : CutData n m) (k b c : ℕ) : Prop :=
  C.valid ∧ Function.Injective C.z ∧
  (∀ i j,rel P i j →
    (i∈maskSet n C.d ∧ j∈maskSet n C.d) ∨
    (i∈maskSet n C.u ∧ j∈maskSet n C.u) → C.z i < C.z j) ∧
  (∀ i j,rel P i j → j∈maskSet n C.d → i∈maskSet n C.d) ∧
  (∀ i j,rel P i j → i∈maskSet n C.u → j∈maskSet n C.u) ∧
  (maskSet n C.d).card≤k ∧ k<(maskSet n C.d).card+m ∧
  c≤(C.X P).card+(C.Y P).card ∧ c≤b

theorem blockProjectionCheck_valid {n m : ℕ} {rows : Array ℕ} {C : CutData n m}
    {k b c : ℕ} (h : blockProjectionCheck rows C k b c=true) :
    BlockProjectionValid (decode n rows) C k b c := by
  simp only [blockProjectionCheck,Bool.and_eq_true,allFin_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,hi⟩,hz⟩,hd⟩,hu⟩,hcount⟩ := h
  have hV:=CutData.linearValidB_sound hv
  let K:=C.toCut hV
  let P:=decode n rows
  let z : Fin n→ℕ := fun i=>(C.z i).val
  have hzi : Function.Injective z := fun a d he => permutationMaskCheck_injective hi (Fin.ext he)
  have hD : ∀ i j,rel P i j→j∈K.D→i∈K.D := by
    intro i j hp hj
    have hj' : C.d.testBit j.val=true := by simpa [K,CutData.toCut,maskSet] using hj
    cases hi' : C.d.testBit i.val
    · have hzero : rows[i.val]! &&& C.d = 0 := by simpa [hi'] using hd i
      have hf := (and_eq_zero_iff_bits _ _).mp hzero j.val hp
      simp [hj'] at hf
    · simpa [K,CutData.toCut,maskSet] using hi'
  have hU : ∀ i j,rel P i j→i∈K.U→j∈K.U := by
    intro i j hp hi'
    have hx : C.u.testBit i.val=true := by simpa [K,CutData.toCut,maskSet] using hi'
    have he : rows[i.val]! &&& C.u = rows[i.val]! := by simpa [hx] using hu i
    have hj := (and_eq_left_iff_bits _ _).mp he j.val hp
    simpa [K,CutData.toCut,maskSet] using hj
  have hzp : ∀i j,rel P i j→(i∈K.D∧j∈K.D)∨(i∈K.U∧j∈K.U)→z i<z j := by
    intro i j hp hb
    change C.z i<C.z j
    rcases hb with ⟨ha,hb⟩|⟨ha,hb⟩
    · have ha' : C.d.testBit i.val=true := by simpa [K,CutData.toCut,maskSet] using ha
      have hb' : C.d.testBit j.val=true := by simpa [K,CutData.toCut,maskSet] using hb
      have ht := hz i
      simp only [ha',if_true] at ht
      have hj:=allFin_iff.mp ht j
      simpa [P,rel,hb',show decode n rows i j=true from hp] using hj
    · have ha' : C.u.testBit i.val=true := by simpa [K,CutData.toCut,maskSet] using ha
      have hb' : C.u.testBit j.val=true := by simpa [K,CutData.toCut,maskSet] using hb
      have hd' : C.d.testBit i.val=false := by
        cases he:C.d.testBit i.val
        · rfl
        · have hiD:i∈K.D := by simpa [K,CutData.toCut,maskSet] using he
          exact False.elim (Finset.disjoint_left.mp K.disjoint hiD ha)
      have ht:=hz i
      simp only [hd',if_false,ha',if_true] at ht
      have hj:=allFin_iff.mp ht j
      simpa [P,rel,hb',show decode n rows i j=true from hp] using hj
  have hk : K.D.card≤k := by simpa [K,CutData.toCut,countFin_eq,maskSet] using hcount.1
  have hkm : k<K.D.card+m := by simpa [K,CutData.toCut,countFin_eq,maskSet] using hcount.2.1
  have hxy : c≤(C.X P).card+(C.Y P).card := by
    rw [←CutData.xCount_eq,←CutData.yCount_eq]
    exact hcount.2.2.1
  exact ⟨hV,permutationMaskCheck_injective hi,hzp,hD,hU,hk,hkm,hxy,hcount.2.2.2⟩

#print axioms blockProjectionCheck_valid
end SelectionProjection.Certificate
