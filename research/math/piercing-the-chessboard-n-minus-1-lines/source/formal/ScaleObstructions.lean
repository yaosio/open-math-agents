import MixedPairs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ChessboardScale
open ChessboardMixed

def scale (a b : ℤ) (p : Pt) : Pt := (a*p.1,b*p.2)

theorem det_scale (a b : ℤ) (p q r : Pt) :
    det (scale a b p) (scale a b q) (scale a b r) = (a*b)*det p q r := by
  unfold det scale
  dsimp
  ring

theorem sgn_scale (a b : ℤ) (p q : Pt) :
    sgn (scale a b p) (scale a b q) = (a*b)*sgn p q := by
  unfold sgn scale
  dsimp
  ring

theorem dist_scale_le {a b : ℤ} (ha : 1≤a) (hb : 1≤b) (p q : Pt) :
    dist (scale a b p) (scale a b q) ≤ (a*b)*dist p q := by
  have ha' : 0≤a := by omega
  have hb' : 0≤b := by omega
  have h1 : a≤a*b := by nlinarith [mul_nonneg ha' (show 0≤b-1 by omega)]
  have h2 : b≤a*b := by nlinarith [mul_nonneg hb' (show 0≤a-1 by omega)]
  unfold dist scale
  dsimp
  rw [show a*q.1-a*p.1=a*(q.1-p.1) by ring,show b*q.2-b*p.2=b*(q.2-p.2) by ring,
      abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg hb',mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))

theorem bad_scale {a b : ℤ} (ha : 1≤a) (hb : 1≤b) {p q r : Pt}
    (h : Bad p q r) : Bad (scale a b p) (scale a b q) (scale a b r) := by
  have hpos : 0<a*b := mul_pos (by omega) (by omega)
  unfold Bad at h ⊢
  rw [det_scale,abs_mul,abs_of_pos hpos]
  exact ⟨mul_pos hpos h.1,
    (dist_scale_le ha hb p q).trans (mul_le_mul_of_nonneg_left h.2.1 hpos.le),
    (dist_scale_le ha hb p r).trans (mul_le_mul_of_nonneg_left h.2.2.1 hpos.le),
    (dist_scale_le ha hb q r).trans (mul_le_mul_of_nonneg_left h.2.2.2 hpos.le)⟩

/-- Any obstruction to three points sharing a descending strip survives
independent positive integral expansion of both axes. -/
def Forbidden (p q r : Pt) : Prop :=
  0<sgn p q ∨ 0<sgn p r ∨ 0<sgn q r ∨ Bad p q r

theorem forbidden_scale {a b : ℤ} (ha : 1≤a) (hb : 1≤b) {p q r : Pt}
    (h : Forbidden p q r) : Forbidden (scale a b p) (scale a b q) (scale a b r) := by
  have hpos : 0<a*b := mul_pos (by omega) (by omega)
  unfold Forbidden at h ⊢
  rw [sgn_scale,sgn_scale,sgn_scale]
  rcases h with h|h|h|h
  · exact Or.inl (mul_pos hpos h)
  · exact Or.inr (Or.inl (mul_pos hpos h))
  · exact Or.inr (Or.inr (Or.inl (mul_pos hpos h)))
  · exact Or.inr (Or.inr (Or.inr (bad_scale ha hb h)))

end ChessboardScale
#print axioms ChessboardScale.forbidden_scale
