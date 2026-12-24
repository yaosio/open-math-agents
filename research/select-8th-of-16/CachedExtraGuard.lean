import FastExtra
namespace SelectionProjection.Certificate

def cachedExtraGuard {n m : ℕ} (C : CutData n m)
    (X Y : ℕ) (i j : Fin n) : Bool :=
  let p:=if C.fixedB i j then (i,j) else (j,i)
  decide (C.keep i=none ∨ C.keep j=none) &&
  (C.d.testBit p.1.val || C.u.testBit p.2.val) &&
  !(X.testBit p.1.val && !C.u.testBit p.2.val) &&
  !(Y.testBit p.2.val && !C.d.testBit p.1.val)

theorem cachedExtraGuard_eq {n m : ℕ} {C : CutData n m} {P : Matrix n}
    {X Y : ℕ} (hX:∀ i:Fin n,X.testBit i.val=C.xB P i)
    (hY:∀ i:Fin n,Y.testBit i.val=C.yB P i) (i j : Fin n) :
    cachedExtraGuard C X Y i j=C.extraGuardB P i j := by
  simp only [cachedExtraGuard,CutData.extraGuardB,hX,hY]

#print axioms cachedExtraGuard_eq
end SelectionProjection.Certificate
