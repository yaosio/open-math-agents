import GuardedWideLedger
import FastRect
namespace SelectionProjection.Certificate.WideGeneral
open MaskGeneral Finset

theorem zeroCutExtra {n m : ℕ} {C : CutData n m} {P : Matrix n}
    (hv:C.valid) (hX:∀ i,C.xB P i=false) (hY:∀ i,C.yB P i=false)
    {i j : Fin n}
    (hd:C.d.testBit i.val=true ∨ C.u.testBit i.val=true ∨
        C.d.testBit j.val=true ∨ C.u.testBit j.val=true) :
    C.extraGuardB P i j=true := by
  let K:=C.toCut hv
  have hnone (x : Fin n) (hx:C.d.testBit x.val=true ∨ C.u.testBit x.val=true) :
      C.keep x=none := by
    by_contra h
    have hh:=K.retained x |>.mp h
    rcases hx with hD|hU
    · exact hh.1 (by simpa [K,CutData.toCut,maskSet] using hD)
    · exact hh.2 (by simpa [K,CutData.toCut,maskSet] using hU)
  have hkeep : C.keep i=none ∨ C.keep j=none := by
    rcases hd with h|h|h|h
    · exact Or.inl (hnone i (Or.inl h))
    · exact Or.inl (hnone i (Or.inr h))
    · exact Or.inr (hnone j (Or.inl h))
    · exact Or.inr (hnone j (Or.inr h))
  unfold CutData.extraGuardB
  simp only [hkeep,decide_true,Bool.true_and,hX,hY,Bool.false_and,Bool.not_false,Bool.and_true]
  unfold CutData.fixedB
  cases di:C.d.testBit i.val <;> cases dj:C.d.testBit j.val <;>
    cases ui:C.u.testBit i.val <;> cases uj:C.u.testBit j.val <;>
    simp_all <;> split <;> simp_all

def deletedPairMask (n D U : ℕ) : ℕ :=
  fastRect (D|||U) (2^n-1) ||| fastRect (2^n-1) (D|||U)

theorem deletedPairMask_sound {n D U : ℕ} (h16:n≤16) (i j : Fin n)
    (h:(deletedPairMask n D U).testBit (16*i.val+j.val)=true) :
    D.testBit i.val=true ∨ U.testBit i.val=true ∨
    D.testBit j.val=true ∨ U.testBit j.val=true := by
  let i' : Fin 16 := ⟨i.val,lt_of_lt_of_le i.isLt h16⟩
  let j' : Fin 16 := ⟨j.val,lt_of_lt_of_le j.isLt h16⟩
  change (deletedPairMask n D U).testBit (16*i'.val+j'.val)=true at h
  simp only [deletedPairMask,Nat.testBit_or,fastRect_eq,rectWord_bit (D|||U) (2^n-1) i' j',
    rectWord_bit (2^n-1) (D|||U) i' j',Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    i',j',i.isLt,j.isLt,decide_true,Bool.and_true,Bool.true_and,Bool.or_eq_true] at h
  tauto

def zeroWordCutCheck (n P k b : ℕ) (G : WordCut) : Bool :=
  if hn:0<n then
    let C:=G.cut.unpack hn
    linearProjectionCheck (wordMatrix n P) C k b G.charge &&
    decide (G.kept=retainedWord n C.d C.u) &&
    allFin n (fun i=>!C.xB (wordMatrix n P) i && !C.yB (wordMatrix n P) i) &&
    decide (G.extra&&&deletedPairMask n C.d C.u=G.extra)
  else false

theorem zeroWordCutCheck_sound {n P k b : ℕ} {G : WordCut}
    (h16:n≤16) (h:zeroWordCutCheck n P k b G=true) : wordCutCheck n P k b G=true := by
  by_cases hn:0<n
  · simp only [zeroWordCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq,allFin_iff,Bool.not_eq_true'] at h
    obtain ⟨⟨⟨hc,hs⟩,hxy⟩,he⟩:=h
    obtain ⟨hv,_,_,_,_,_,_,_,_⟩:=of_decide_eq_true (linearProjectionCheck_valid hc)
    simp only [wordCutCheck,dif_pos hn,Bool.and_eq_true,decide_eq_true_eq,allFin_iff]
    refine ⟨⟨hc,hs⟩,?_⟩
    intro i j
    cases hbit:G.extra.testBit (16*i.val+j.val) with
    | false=>simp
    | true=>
      have hd:=(and_eq_left_iff_bits _ _).mp he _ hbit
      simp only [Bool.not_true,Bool.false_or]
      exact zeroCutExtra hv (fun i=>(hxy i).1) (fun i=>(hxy i).2) (deletedPairMask_sound h16 i j hd)
  · simp [zeroWordCutCheck,hn] at h

#print axioms zeroWordCutCheck_sound
end SelectionProjection.Certificate.WideGeneral
