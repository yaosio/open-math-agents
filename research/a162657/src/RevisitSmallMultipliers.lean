import RevisitTripleCreditBank
import RevisitPerfectCatalyst
namespace RevisitSmallMultipliers
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid RevisitReversibleWalk RevisitMaxDefect
set_option maxHeartbeats 12000000

/-- Multiperfect block of index 3, funded from stock 2. -/
theorem bank3:RevisitCanonicalWalk.Walk true 2 120 6 4:=by
  have h0:RevisitCanonicalWalk.Walk true 2 1 2 0:=RevisitCanonicalWalk.Walk.start
  have h1:RevisitCanonicalWalk.Walk true 2 2 3 1:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=0) (d:=1) (R:=1) h0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2:RevisitCanonicalWalk.Walk true 2 6 4 2:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=0) (d:=1) (R:=2) h1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3:RevisitCanonicalWalk.Walk true 2 24 5 3:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=1) (d:=2) (R:=3) h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4:RevisitCanonicalWalk.Walk true 2 120 6 4:=
    RevisitCanonicalWalk.Walk.step (p:=5) (e:=0) (d:=1) (R:=24) h3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h4

/-- Multiperfect block of index 4, funded from stock 4. -/
theorem bank4:RevisitCanonicalWalk.Walk true 4 32760 16 7:=by
  have h0:RevisitCanonicalWalk.Walk true 4 1 4 0:=RevisitCanonicalWalk.Walk.start
  have h1:RevisitCanonicalWalk.Walk true 4 2 6 1:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=0) (d:=1) (R:=1) h0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2:RevisitCanonicalWalk.Walk true 4 6 8 2:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=0) (d:=1) (R:=2) h1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3:RevisitCanonicalWalk.Walk true 4 24 10 3:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=1) (d:=2) (R:=3) h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4:RevisitCanonicalWalk.Walk true 4 120 12 4:=
    RevisitCanonicalWalk.Walk.step (p:=5) (e:=0) (d:=1) (R:=24) h3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5:RevisitCanonicalWalk.Walk true 4 360 13 5:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=1) (d:=1) (R:=40) h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6:RevisitCanonicalWalk.Walk true 4 4680 14 6:=
    RevisitCanonicalWalk.Walk.step (p:=13) (e:=0) (d:=1) (R:=360) h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7:RevisitCanonicalWalk.Walk true 4 32760 16 7:=
    RevisitCanonicalWalk.Walk.step (p:=7) (e:=0) (d:=1) (R:=4680) h6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h7

/-- Multiperfect block of index 5, funded from stock 32. -/
theorem bank5:RevisitCanonicalWalk.Walk true 32 14182439040 160 13:=by
  have h0:RevisitCanonicalWalk.Walk true 32 1 32 0:=RevisitCanonicalWalk.Walk.start
  have h1:RevisitCanonicalWalk.Walk true 32 2 48 1:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=0) (d:=1) (R:=1) h0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2:RevisitCanonicalWalk.Walk true 32 6 64 2:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=0) (d:=1) (R:=2) h1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3:RevisitCanonicalWalk.Walk true 32 24 80 3:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=1) (d:=2) (R:=3) h2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4:RevisitCanonicalWalk.Walk true 32 96 84 4:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=3) (d:=2) (R:=3) h3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5:RevisitCanonicalWalk.Walk true 32 384 85 5:=
    RevisitCanonicalWalk.Walk.step (p:=2) (e:=5) (d:=2) (R:=3) h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6:RevisitCanonicalWalk.Walk true 32 6528 90 6:=
    RevisitCanonicalWalk.Walk.step (p:=17) (e:=0) (d:=1) (R:=384) h5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7:RevisitCanonicalWalk.Walk true 32 58752 100 7:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=1) (d:=2) (R:=2176) h6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8:RevisitCanonicalWalk.Walk true 32 293760 120 8:=
    RevisitCanonicalWalk.Walk.step (p:=5) (e:=0) (d:=1) (R:=58752) h7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h9:RevisitCanonicalWalk.Walk true 32 881280 121 9:=
    RevisitCanonicalWalk.Walk.step (p:=3) (e:=3) (d:=1) (R:=10880) h8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10:RevisitCanonicalWalk.Walk true 32 9694080 132 10:=
    RevisitCanonicalWalk.Walk.step (p:=11) (e:=0) (d:=1) (R:=881280) h9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h11:RevisitCanonicalWalk.Walk true 32 106634880 133 11:=
    RevisitCanonicalWalk.Walk.step (p:=11) (e:=1) (d:=1) (R:=881280) h10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12:RevisitCanonicalWalk.Walk true 32 2026062720 140 12:=
    RevisitCanonicalWalk.Walk.step (p:=19) (e:=0) (d:=1) (R:=106634880) h11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13:RevisitCanonicalWalk.Walk true 32 14182439040 160 13:=
    RevisitCanonicalWalk.Walk.step (p:=7) (e:=0) (d:=1) (R:=2026062720) h12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h13

#print axioms bank3
#print axioms bank4
#print axioms bank5
end RevisitSmallMultipliers
