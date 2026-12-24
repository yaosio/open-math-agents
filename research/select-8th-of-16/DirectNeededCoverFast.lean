import CompactSeedFast
namespace SelectionProjection.Certificate.WideGeneral

/-- The stored representatives may be oriented to use one side of the
renamed relation directly. Symmetry of comparison refutation is handled
later, so the expensive wide transpose need not be computed. -/
def directNeededCheck (B : WideBatch) : Bool :=
  B.routes.all (wideStageValid B.logSize) &&
  wideSetRangeCheck B.WS B.WT B.logSize B.routes &&
  decide (B.renamed=wideRouteDirect B.WQ B.logSize B.routes) &&
  (let A:=B.WP&&&wideRect B.WS B.WS B.logSize
   decide (A&&&B.renamed=A)) &&
  decide (B.coverage&&&
    ((B.renamed&&&wideRect B.WS B.WS B.logSize)|||B.WE)=B.coverage)

theorem directNeededCheck_sound {B : WideBatch} (h:directNeededCheck B=true) :
    neededCheck B=true := by
  simp only [directNeededCheck,neededCheck,Bool.and_eq_true,decide_eq_true_eq] at *
  obtain ⟨⟨⟨⟨hv,hr⟩,hq⟩,hi⟩,hc⟩:=h
  refine ⟨⟨⟨⟨hv,hr⟩,hq⟩,hi⟩,?_⟩
  rw [and_eq_left_iff_bits] at hc ⊢
  intro i hbit
  have hh:=hc i hbit
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true] at hh ⊢
  rcases hh with ⟨hr,hw⟩|he
  · exact Or.inl ⟨Or.inl hr,hw⟩
  · exact Or.inr he

#print axioms directNeededCheck_sound
end SelectionProjection.Certificate.WideGeneral
