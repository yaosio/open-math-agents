import Mod16Phase1
import Mod16Phase2
import Mod16Phase3
import Mod16Phase4

namespace SelectionProjection.Certificate.WideGeneral.Mod16PhaseRoot
theorem no28 : ¬ ∃ t:LTSSelect16Statement.Tree,t.Selects8∧t.depth≤28 :=
  Mod16Reduction.main Mod16Phase1.result Mod16Phase2.result Mod16Phase3.result Mod16Phase4.result
#print axioms no28
end SelectionProjection.Certificate.WideGeneral.Mod16PhaseRoot
