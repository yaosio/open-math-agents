import RevisitMinimalWalk
namespace RevisitReverseGate
open Phase19 RankCarry CrossCarry ChargeArithmetic PeriodicAdjoin ChargePeriods DenominatorGrid
set_option maxHeartbeats 9000000

/-- A reverse update has no p-stock affordability constraint.
The same exact locked period determines its legality. -/
theorem reverse_iff {p L Z g d:ℕ} (hp:p.Prime) (hL:0<L)
    (hd:d<L) (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k) :
    (∃W:ℕ,Z*p^d*G p (L-d)=W*G p L) ↔ g∣d :=by
  have hc:(G p L).Coprime (p^d):=RankThreeSaturationHigh.geom_coprime_pow hp hL
  constructor
  · rintro ⟨W,hW⟩
    have hD:G p L∣p^d*(Z*G p (L-d)):=⟨W,by rw [mul_comm (G p L) W,←hW];ring⟩
    have hG:=hc.dvd_of_dvd_mul_left hD
    have hGateD: g∣L-d:=(hGate _).mp hG
    have hSub:=Nat.dvd_sub hgL hGateD
    rwa [show L-(L-d)=d by omega] at hSub
  · intro h
    have hG:G p L∣Z*G p (L-d):=(hGate _).mpr (Nat.dvd_sub hgL h)
    obtain ⟨U,hU⟩:=hG
    exact ⟨U*p^d,by rw [show Z*p^d*G p (L-d)=p^d*(Z*G p (L-d)) by ring,hU];ring⟩

/-- Exact criterion for existence of any downward move on a row. -/
theorem any_reverse_iff {p L Z g:ℕ} (hp:p.Prime) (hL:0<L)
    (hg:0<g) (hgL:g∣L) (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k) :
    (∃d:ℕ,0<d∧d<L∧∃W:ℕ,Z*p^d*G p (L-d)=W*G p L) ↔ g<L :=by
  constructor
  · rintro ⟨d,hd,hdL,hW⟩
    exact lt_of_le_of_lt (Nat.le_of_dvd hd ((reverse_iff hp hL hdL hgL hGate).mp hW)) hdL
  · intro h
    exact ⟨g,hg,h,(reverse_iff hp hL h hgL hGate).mpr (dvd_refl _)⟩

/-- In either direction all feasible row lengths lie in a single
divisibility class, constrained in the forward direction by stock. -/
theorem reverse_then_forward {p L Z g d:ℕ} (hp:p.Prime) (hL:0<L)
    (hd:0<d) (hdL:d<L) (hgL:g∣L)
    (hGate:∀k:ℕ,G p L∣Z*G p k↔g∣k) (hD:g∣d) :
    ∃W:ℕ,p^d∣W∧W*G p L=Z*p^d*G p (L-d) :=by
  have hG:G p L∣Z*G p (L-d):=(hGate _).mpr (Nat.dvd_sub hgL hD)
  obtain ⟨U,hU⟩:=hG
  refine ⟨U*p^d,dvd_mul_left _ _,?_⟩
  rw [show Z*p^d*G p (L-d)=p^d*(Z*G p (L-d)) by ring,hU];ring

#print axioms reverse_iff
#print axioms any_reverse_iff
#print axioms reverse_then_forward
end RevisitReverseGate
