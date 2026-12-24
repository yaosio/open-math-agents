import WordAdjacentMedian
import StatementBridge
namespace SelectionProjection.Certificate.WideGeneral
theorem wordRoot_no28 (h:(⟨16,7,28,0⟩ : WordClaim).Sound) :
    ¬ ∃ t : LTSSelect16Statement.Tree,t.Selects8 ∧ t.depth≤28 := by
  rintro ⟨t,hs,hd⟩
  exact h ⟨t.toSelection,by
    intro v hv _
    exact t.Selects8_toSelection hs 28 hd v hv (by simp)⟩
#print axioms wordRoot_no28
end SelectionProjection.Certificate.WideGeneral
