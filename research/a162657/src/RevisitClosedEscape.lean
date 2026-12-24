import RevisitCatalyticEscape
namespace RevisitClosedEscape
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk
set_option maxHeartbeats 10000000

/-- No fresh stock prime is present at this reachable rigid local trap.
Nevertheless four inverse canonical moves reach an accepting state,
transferring the defect before removing it. This is a diagnostic example,
not new denominator coverage. -/
theorem reach_trap221:Reach 221 13411167530342400 1190:=by
  have h0:Reach 221 1 221:=Reach.start
  have h1:Reach 221 17 234:=Reach.up h0
    ⟨17,0,1,1,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h2:Reach 221 34 351:=Reach.up h1
    ⟨2,0,1,17,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h3:Reach 221 102 468:=Reach.up h2
    ⟨3,0,1,34,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h4:Reach 221 204 546:=Reach.up h3
    ⟨2,1,1,51,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h5:Reach 221 1428 624:=Reach.up h4
    ⟨7,0,1,204,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h6:Reach 221 11424 702:=Reach.up h5
    ⟨2,2,3,357,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h7:Reach 221 102816 780:=Reach.up h6
    ⟨3,1,2,3808,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h8:Reach 221 514080 936:=Reach.up h7
    ⟨5,0,1,102816,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h9:Reach 221 6683040 1008:=Reach.up h8
    ⟨13,0,1,514080,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h10:Reach 221 46781280 1026:=Reach.up h9
    ⟨7,1,1,954720,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h11:Reach 221 888844320 1080:=Reach.up h10
    ⟨19,0,1,46781280,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h12:Reach 221 4444221600 1116:=Reach.up h11
    ⟨5,1,1,177768864,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h13:Reach 221 137770869600 1152:=Reach.up h12
    ⟨31,0,1,4444221600,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h14:Reach 221 1102166956800 1168:=Reach.up h13
    ⟨2,5,3,4305339675,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h15:Reach 221 8817335654400 1170:=Reach.up h14
    ⟨2,8,3,4305339675,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h16:Reach 221 79356020889600 1183:=Reach.up h15
    ⟨3,3,2,326567987200,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h17:Reach 221 13411167530342400 1190:=Reach.up h16
    ⟨13,1,2,6104309299200,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact h17

theorem escape221 (h:Reach 221 13411167530342400 1190):
    Reach 221 17221358700 1024:=by
  have h1:Reach 221 79356020889600 1183:=Reach.down h
    ⟨13,1,2,6104309299200,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h2:Reach 221 8817335654400 1170:=Reach.down h1
    ⟨3,3,2,326567987200,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h3:Reach 221 137770869600 1152:=Reach.down h2
    ⟨2,5,6,4305339675,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have h4:Reach 221 17221358700 1024:=Reach.down h3
    ⟨2,2,3,4305339675,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact h4

theorem witness221:Den 17221358700=221:=sound (by decide) (escape221 reach_trap221) (by decide)

/-- In particular every prime of residual stock is already used. -/
theorem trap221_no_fresh_stock : 1190∣13411167530342400:=by decide

#print axioms reach_trap221
#print axioms escape221
#print axioms witness221
#print axioms trap221_no_fresh_stock
end RevisitClosedEscape
