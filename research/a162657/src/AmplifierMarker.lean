import AdaptiveSourceDensity
namespace AmplifierMarker
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid Finset Polynomial
set_option maxHeartbeats 5000000

/-- If the shifted length contains the other target q as a divisor,
the p/2 amplifier always has a low-credit q-neutral root available.
No logarithmic size condition is needed. -/
theorem marker_close {p q a b T:ℕ} (hp:p.Prime) (hq:q.Prime) (hpq:p<q) (hp3:3≤p)
    (ha:0<a) (hb:0<b) (hT:0<T) (hTC:T.Coprime (p*q)) (hRatio:sig T*2=p*T)
    (hOdd:Odd (a+v p (G q (b+1))+2))
    (hAvoid:(G p (a+v p (G q (b+1))+2)).Coprime T)
    (hMarker:q∣a+v p (G q (b+1))+2):
    ∃m:ℕ,0<m∧Den m=p^a*q^b:=by
  by_contra hNo
  have hQuiet:=GeneralCouponRoughness.shifted_quiet hp hq hpq hNo
  obtain ⟨r,hr,hrC,hLow⟩:=SquarefreeLayerResidue.low_root hp hp3 hq.one_lt hq.squarefree
  have hFund:r∣G p (a+v p (G q (b+1))+2):=
    hrC.trans (SquarefreeLayerResidue.cyclo_funds hp.one_lt hq.one_lt hMarker)
  obtain ⟨_,hrp,hrq,_⟩:=RootPairObstruction.eligible (a:=a+v p (G q (b+1))) hp hq hp3 hOdd hQuiet hAvoid hr hFund
  have hNeutral:=SquarefreeLayerStock.marker_neutral hp hq hpq hq.one_lt hq.squarefree (dvd_refl q) hr hrp hrq hrC
  exact hNeutral (GeneralCouponRoughness.low_root_collision hp hq hpq hp3 ha hb hT hTC hRatio hOdd hAvoid hNo hr hFund hLow).1

theorem thirteen_marker {q a b:ℕ} (hq:q.Prime) (h:1093<q) (ha:0<a) (hb:0<b)
    (hMarker:q∣a+v 13 (G q (b+1))+2):
    ∃m:ℕ,0<m∧Den m=13^a*q^b:=by
  by_contra hNo
  obtain ⟨hO,h3⟩:=ThirteenRoughness.length_restriction hq h ha hb hNo
  exact hNo (marker_close (by decide : (13:ℕ).Prime) hq (by omega) (by decide) ha hb
    ThirteenAmpData.Tpos (ThirteenRoughness.large_cop hq h) ThirteenAmpData.T_ratio hO (ThirteenAmpData.avoid hO h3) hMarker)
#print axioms marker_close
#print axioms thirteen_marker
end AmplifierMarker
