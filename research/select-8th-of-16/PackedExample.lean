import PackedLedger
namespace SelectionProjection.Certificate
def pair3 : PackedClaim := ⟨3,1,1,#[2,0,0]⟩
def root3 : PackedClaim := ⟨3,1,2,#[0,0,0]⟩
def choice3 (i j : Fin 3) : Bool × Reference 3 :=
  (true, 0, fun x => if x == i then 0 else if x == j then 1 else 2)

theorem hardPair3 : pair3.Sound := by
  apply rankTwoCheck_sound
  decide

theorem hardRoot3 : root3.Sound := by
  apply branchRefCheck_sound (prior := #[pair3]) (choice := choice3)
  · intro q hq
    have hh : q = pair3 := by simpa using hq
    simpa [hh] using hardPair3
  · decide

#print axioms hardRoot3
end SelectionProjection.Certificate
