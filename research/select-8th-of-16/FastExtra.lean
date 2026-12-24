import RawLocal
namespace SelectionProjection.Certificate
def CutData.xB {n m : ℕ} (C : CutData n m) (P : Matrix n) (i : Fin n) : Bool :=
  C.d.testBit i.val && allFin n (fun j => !P i j || C.u.testBit j.val)
def CutData.yB {n m : ℕ} (C : CutData n m) (P : Matrix n) (i : Fin n) : Bool :=
  C.u.testBit i.val && allFin n (fun j => !P j i || C.d.testBit j.val)
theorem CutData.xB_eq {n m : ℕ} (C : CutData n m) (P : Matrix n) (i : Fin n) :
    C.xB P i = decide (i ∈ C.X P) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CutData.xB,CutData.X,maskSet,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.and_eq_true,allFin_iff,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    intro j hj
    simpa [hj] using hs j
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    intro j
    cases hj : P i j
    · exact Or.inl rfl
    · exact Or.inr (hs j hj)
theorem CutData.yB_eq {n m : ℕ} (C : CutData n m) (P : Matrix n) (i : Fin n) :
    C.yB P i = decide (i ∈ C.Y P) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CutData.yB,CutData.Y,maskSet,Finset.mem_filter,Finset.mem_univ,true_and,
    Bool.and_eq_true,allFin_iff,decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    intro j hj
    simpa [hj] using hs j
  · rintro ⟨h,hs⟩
    refine ⟨h,?_⟩
    intro j
    cases hj : P j i
    · exact Or.inl rfl
    · exact Or.inr (hs j hj)
/-- Check a wasted projected query without constructing either finite
set of charged vertices. -/
def CutData.extraGuardB {n m : ℕ} (C : CutData n m) (P : Matrix n)
    (i j : Fin n) : Bool :=
  let p := if C.fixedB i j then (i,j) else (j,i)
  decide (C.keep i = none ∨ C.keep j = none) &&
  (C.d.testBit p.1.val || C.u.testBit p.2.val) &&
  !(C.xB P p.1 && !C.u.testBit p.2.val) &&
  !(C.yB P p.2 && !C.d.testBit p.1.val)

theorem CutData.extraGuardB_eq {n m : ℕ} (C : CutData n m) (P : Matrix n)
    (i j : Fin n) :
    C.extraGuardB P i j =
      (let p := if C.fixedB i j then (i,j) else (j,i)
       decide (C.keep i = none ∨ C.keep j = none) &&
       decide (p.1 ∈ maskSet n C.d ∨ p.2 ∈ maskSet n C.u) &&
       decide (¬(p.1 ∈ C.X P ∧ p.2 ∉ maskSet n C.u)) &&
       decide (¬(p.2 ∈ C.Y P ∧ p.1 ∉ maskSet n C.d))) := by
  unfold CutData.extraGuardB
  simp only [CutData.xB_eq,CutData.yB_eq]
  apply Bool.eq_iff_iff.mpr
  simp [Bool.and_eq_true,Bool.or_eq_true,maskSet]
#print axioms CutData.extraGuardB_eq
#print axioms CutData.xB_eq
#print axioms CutData.yB_eq
end SelectionProjection.Certificate
