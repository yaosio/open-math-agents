import BlockProjection
import LinearProjection
import PermutationMask
import WordMasks
namespace SelectionProjection.Certificate
open Finset

/-- The deleted-block order is checked only inside D and U.
Packed word tests validate the ideal and filter conditions. -/
def blockProjectionCheck {n m : ℕ} (rows : Array ℕ) (C : CutData n m)
    (k b c : ℕ) : Bool :=
  C.linearValidB &&
  permutationMaskCheck C.z &&
  allFin n (fun i =>
    if C.d.testBit i.val then
      allFin n (fun j => !C.d.testBit j.val || !decode n rows i j || decide (C.z i<C.z j))
    else if C.u.testBit i.val then
      allFin n (fun j => !C.u.testBit j.val || !decode n rows i j || decide (C.z i<C.z j))
    else true) &&
  allFin n (fun i => C.d.testBit i.val || decide (rows[i.val]! &&& C.d = 0)) &&
  allFin n (fun i => !C.u.testBit i.val || decide (rows[i.val]! &&& C.u = rows[i.val]!)) &&
  decide (countFin n (fun i => C.d.testBit i.val) ≤ k ∧
    k < countFin n (fun i => C.d.testBit i.val)+m ∧
    c ≤ C.xCount (decode n rows)+C.yCount (decode n rows) ∧ c≤b)

theorem blockProjectionCheck_sound {n m : ℕ} {rows : Array ℕ} {C : CutData n m}
    {k b c : ℕ} (h : blockProjectionCheck rows C k b c=true)
    (hc : Hard (C.induced (decode n rows)) (k-(maskSet n C.d).card) (b-c)) :
    Hard (decode n rows) k b := by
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
  have hX : C.X P ⊆ K.D := Finset.filter_subset _ _
  have hY : C.Y P ⊆ K.U := Finset.filter_subset _ _
  have hXL : ∀ x ∈ C.X P, ∀ y, rel P x y → y ∈ K.U :=
    fun x hx => (Finset.mem_filter.mp hx).2
  have hYU : ∀ x ∈ C.Y P, ∀ y, rel P y x → y ∈ K.D :=
    fun x hx => (Finset.mem_filter.mp hx).2
  let f : Fin m := ⟨0,by omega⟩
  rintro ⟨t,ht⟩
  have hproj:=K.adversarial_projection_blocks (rel P) (rel (C.induced P)) t z hzi hzp
    hD hU (fun _ _ hp=>hp) k b hk hkm (C.X P) (C.Y P) hX hY hXL hYU f ht
  apply hc
  refine ⟨t.project K.keep f (K.fixed z),?_⟩
  intro v hv hp
  obtain ⟨hr,hcost⟩:=hproj v hv hp
  exact ⟨hr,hcost.trans (Nat.sub_le_sub_left hxy b)⟩
#print axioms blockProjectionCheck_sound
end SelectionProjection.Certificate
