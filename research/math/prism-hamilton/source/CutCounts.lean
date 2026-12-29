import Mathlib.Data.Nat.Basic

/-- Cut arithmetic behind planar splitting-off of a 4-valent vertex. -/
theorem badSplitFour (p c m : Nat) (hp : p ≤ 4)
    (hleft : 4 ≤ c + p) (hright : 4 ≤ c + (4-p))
    (hbad : c+m ≤ 2) :
    p = 2 ∧ c = 2 ∧ m = 0 := by omega

/-- Both crossing split obstructions contradict cut submodularity. -/
theorem crossingSplitsImpossible (a b inter union : Nat)
    (ha : a ≤ 2) (hb : b ≤ 2)
    (hi : 3 ≤ inter) (hu : 3 ≤ union)
    (submod : inter + union ≤ a+b) : False := by omega

/-- Incidence count for a bad pentagon smoothing: a and b are joined,
    their side contains them both, and p is the number of ports on that side. -/
theorem badPentagon (p c : Nat) (hp : 2 ≤ p) (hp5 : p ≤ 5)
    (hleft : 4 ≤ c+p) (hbad : c+(p-2) ≤ 2)
    (hconn : 1 ≤ c) (hright : 4 ≤ c+(5-p)) :
    p = 2 ∧ c = 2 := by omega

/-- Four-cell uncrossing equalities force both consecutive-port edges. -/
theorem pentagonAdjacentEdges (x y z w : Nat)
    (hA : x+w = 2) (hB : x+y = 2) (hC : y+z = 2)
    (hD : z+w = 2) (hX : y+w = 2) (hY : x+z = 2) :
    x = 1 ∧ y = 1 ∧ z = 1 ∧ w = 1 := by omega

#print axioms badSplitFour
#print axioms crossingSplitsImpossible
#print axioms badPentagon
#print axioms pentagonAdjacentEdges
