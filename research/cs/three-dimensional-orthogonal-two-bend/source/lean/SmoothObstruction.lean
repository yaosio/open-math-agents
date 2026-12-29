import Mathlib.Tactic
namespace SmoothObstruction
set_option maxHeartbeats 2000000 in
/-- Unbounded order-invariant port obstruction for matching 01,23,45 in
the verified K7 drawing. Each disjunction is a necessary condition for a
route with at most two bends and the fixed source port, after any coordinate
stretch. Destination ports are x-,x+,y-,y+,z-,z+ indexed 0..5. Same-axis
routes require a shared perpendicular coordinate; opposite signs also
require the destination to be on the source's outward side. Distinct-axis
routes require both directions to face the other endpoint. -/
theorem fixed_blocked
    (x1 x2 x3 x4 y1 y2 y3 y4 y5 z1 z2 z3 z5 x y z a b c d e f : Int)
    (hx1 : x1<x2) (hx2 : x2<x3) (hx3 : x3<x4)
    (hy1 : y1<y2) (hy2 : y2<y3) (hy3 : y3<y4) (hy4 : y4<y5)
    (hz1 : z1<z2) (hz2 : z2<z3) (hz3 : z3<z5)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (af : a ≠ f) (bc : b ≠ c) (bd : b ≠ d) (be : b ≠ e) (bf : b ≠ f) (cd : c ≠ d) (ce : c ≠ e) (cf : c ≠ f) (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (h0 : (a = 0 ∧ (y = y2 ∨ z = z2)) ∨
      (a = 1 ∧ (y = y2 ∨ z = z2) ∧ x < x2) ∨
      (a = 2 ∧ x < x2 ∧ y > y2) ∨
      (a = 3 ∧ x < x2 ∧ y < y2) ∨
      (a = 4 ∧ x < x2 ∧ z > z2) ∨
      (a = 5 ∧ x < x2 ∧ z < z2))
    (h1 : (b = 0 ∧ z < z3 ∧ x > x1) ∨
      (b = 1 ∧ z < z3 ∧ x < x1) ∨
      (b = 2 ∧ z < z3 ∧ y > y3) ∨
      (b = 3 ∧ z < z3 ∧ y < y3) ∨
      (b = 4 ∧ (x = x1 ∨ y = y3)) ∨
      (b = 5 ∧ (x = x1 ∨ y = y3) ∧ z < z3))
    (h2 : (c = 0 ∧ z < z1 ∧ x > x3) ∨
      (c = 1 ∧ z < z1 ∧ x < x3) ∨
      (c = 2 ∧ z < z1 ∧ y > y3) ∨
      (c = 3 ∧ z < z1 ∧ y < y3) ∨
      (c = 4 ∧ (x = x3 ∨ y = y3)) ∨
      (c = 5 ∧ (x = x3 ∨ y = y3) ∧ z < z1))
    (h3 : (d = 0 ∧ z < z3 ∧ x > x3) ∨
      (d = 1 ∧ z < z3 ∧ x < x3) ∨
      (d = 2 ∧ z < z3 ∧ y > y1) ∨
      (d = 3 ∧ z < z3 ∧ y < y1) ∨
      (d = 4 ∧ (x = x3 ∨ y = y1)) ∨
      (d = 5 ∧ (x = x3 ∨ y = y1) ∧ z < z3))
    (h4 : (e = 0 ∧ y > y4 ∧ x > x3) ∨
      (e = 1 ∧ y > y4 ∧ x < x3) ∨
      (e = 2 ∧ (x = x3 ∨ z = z5) ∧ y > y4) ∨
      (e = 3 ∧ (x = x3 ∨ z = z5)) ∨
      (e = 4 ∧ y > y4 ∧ z > z5) ∨
      (e = 5 ∧ y > y4 ∧ z < z5))
    (h5 : (f = 0 ∧ z > z3 ∧ x > x4) ∨
      (f = 1 ∧ z > z3 ∧ x < x4) ∨
      (f = 2 ∧ z > z3 ∧ y > y5) ∨
      (f = 3 ∧ z > z3 ∧ y < y5) ∨
      (f = 4 ∧ (x = x4 ∨ y = y5) ∧ z > z3) ∨
      (f = 5 ∧ (x = x4 ∨ y = y5))) : False := by
  omega

#print axioms fixed_blocked
end SmoothObstruction
