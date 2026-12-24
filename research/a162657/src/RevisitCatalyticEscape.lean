import RevisitFractionalCatalyst
namespace RevisitCatalyticEscape
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 9000000

/-- A targeted critical test, not a family proof: the rigid
one-defect state at n=77 with Z=301 has exact lock 2 and stock
1 at 7; a temporary 43 unlocks two helper reductions and is
then removed, consuming the last 7-credit. Thus an actual
catalytic detour, not a local forward move, repairs it. -/
theorem escape77 (h:Reach 77 9372819456 301):
    Reach 77 240328704 258:=by
  have h1:Reach 77 403031236608 308:=Reach.up h
    ⟨43,0,1,9372819456,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h2:Reach 77 31002402816 286:=Reach.down h1
    ⟨13,0,1,31002402816,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h3:Reach 77 10334134272 264:=Reach.down h2
    ⟨3,1,1,3444711424,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact Reach.down h3
    ⟨43,0,1,240328704,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem escape77_sound (h:Reach 77 9372819456 301):
    Den 240328704=77:=sound (by decide) (escape77 h) (by decide)

/-- Exact reachability of the local obstruction state, independently
of the ordinary search that selected it. -/
theorem reach_trap77:Reach 77 9372819456 301:=by
  have h0:Reach 77 1 77:=Reach.start
  have h1:Reach 77 7 88:=Reach.up h0
    ⟨7,0,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h2:Reach 77 14 132:=Reach.up h1
    ⟨2,0,1,7,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h3:Reach 77 42 176:=Reach.up h2
    ⟨3,0,1,14,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h4:Reach 77 168 220:=Reach.up h3
    ⟨2,1,2,21,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h5:Reach 77 672 231:=Reach.up h4
    ⟨2,3,2,21,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h6:Reach 77 7392 252:=Reach.up h5
    ⟨11,0,1,672,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h7:Reach 77 14784 254:=Reach.up h6
    ⟨2,5,1,231,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h8:Reach 77 1877568 256:=Reach.up h7
    ⟨127,0,1,14784,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h9:Reach 77 240328704 258:=Reach.up h8
    ⟨2,6,7,29337,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h10:Reach 77 10334134272 264:=Reach.up h9
    ⟨43,0,1,240328704,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h11:Reach 77 31002402816 286:=Reach.up h10
    ⟨3,1,1,3444711424,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h12:Reach 77 403031236608 308:=Reach.up h11
    ⟨13,0,1,31002402816,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h13:Reach 77 9372819456 301:=Reach.down h12
    ⟨43,0,1,9372819456,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact h13

theorem catalytic_witness77:Den 240328704=77:=escape77_sound reach_trap77

#print axioms escape77
#print axioms escape77_sound
#print axioms reach_trap77
#print axioms catalytic_witness77
end RevisitCatalyticEscape

