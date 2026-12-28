import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

namespace SafeExtension

/-- The six internal orientations of a three-vertex set, versus the two directed cycles. -/
def cyc (ab ac bc : Bool) : Bool := (ab == bc) && (ab != ac)

/-- Vertex 0 is the distinguished vertex of a four-set, 4 is the added vertex.
  Edge order: 01,02,03,04,12,13,14,23,24,34. -/
def cycle012 (m : Nat) : Bool := cyc (m.testBit 0) (m.testBit 1) (m.testBit 4)
def cycle013 (m : Nat) : Bool := cyc (m.testBit 0) (m.testBit 2) (m.testBit 5)
def cycle023 (m : Nat) : Bool := cyc (m.testBit 1) (m.testBit 2) (m.testBit 7)
def cycle124 (m : Nat) : Bool := cyc (m.testBit 4) (m.testBit 6) (m.testBit 8)
def cycle134 (m : Nat) : Bool := cyc (m.testBit 5) (m.testBit 6) (m.testBit 9)
def cycle234 (m : Nat) : Bool := cyc (m.testBit 7) (m.testBit 8) (m.testBit 9)

/-- No two cyclic internal triangles contain 0. -/
def safe (m : Nat) : Bool :=
  !(cycle012 m && cycle013 m || cycle012 m && cycle023 m || cycle013 m && cycle023 m)

/-- All six compatible pairs of triangles in K5 with the edge 04 forbidden. -/
def pack (m : Nat) : Bool :=
  (!cycle012 m && !cycle134 m) || (!cycle012 m && !cycle234 m) ||
  (!cycle013 m && !cycle124 m) || (!cycle013 m && !cycle234 m) ||
  (!cycle023 m && !cycle124 m) || (!cycle023 m && !cycle134 m)

/-- The local compatibility graph between the three possible triples through
u and the three through x is a hexagon: each is incompatible only with the
triple using the same pair of the other three vertices. Two good triples on
one side and one on the other therefore suffice. -/
theorem compatible_pair (a b c d e f : Bool)
    (ha : (a && b || a && c || b && c) = false)
    (hx : (d && e && f) = false) :
    ((!a && !e) || (!a && !f) ||
      (!b && !d) || (!b && !f) ||
      (!c && !d) || (!c && !e)) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp_all

/-- Of the other three vertices at least two have the same orientation
relative to x. Their triple with x is necessarily transitive. -/
theorem one_through_x (a b c ax bx cx : Bool) :
    (cyc a ax bx && cyc b ax cx && cyc c bx cx) = false := by
  cases a <;> cases b <;> cases c <;> cases ax <;> cases bx <;> cases cx <;> decide

/-- Any choice of the added vertex's orientation permits avoiding the
specified spoke, provided the internal four-set is safe at its endpoint. -/
theorem safe_spoke (m : Nat) (h : safe m = true) : pack m = true := by
  unfold pack
  apply compatible_pair
  · cases a : cycle012 m <;> cases b : cycle013 m <;> cases c : cycle023 m <;> simp_all [safe]
  · unfold cycle124 cycle134 cycle234
    exact one_through_x _ _ _ _ _ _

/-- If abc is cyclic, at least one of the three triples xab, xbc, xca is transitive.
Here the bits record x→a, x→b and x→c, and a→b→c→a. -/
theorem cycle_spoke (xa xb xc : Bool) :
    !(cyc true (!xa) (!xb)) = true ∨
    !(cyc true (!xb) (!xc)) = true ∨
    !(cyc true (!xc) (!xa)) = true := by
  cases xa <;> cases xb <;> cases xc <;> decide

end SafeExtension
#print axioms SafeExtension.safe_spoke
#print axioms SafeExtension.cycle_spoke
