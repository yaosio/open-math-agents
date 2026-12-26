import Lean

/-!
A general high-displacement orbit-packing lemma. 
In a clique of conflicting orbits, align the representatives within conflict
radius of a common anchor. If every nonidentity move displaces every point
by more than three times this radius, all aligned representatives conflict
without an extra move. Consequently an independent collection drawn from
these orbits cannot reuse any group label.
The group model is deliberately abstract: only identity, distance preservation,
triangle inequality and high displacement are needed in these two lemmas.
-/
namespace OrbitPacking

theorem aligned_conflict {X G : Type} (dist : X → X → Nat) (move : G → X → X)
    (unit : G) (r : Nat)
    (symm : ∀ x y, dist x y = dist y x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (identity : ∀ x, move unit x = x)
    (displacement : ∀ g, g ≠ unit → ∀ x, 3*r < dist x (move g x))
    (anchor x y : X) (hx : dist anchor x ≤ r) (hy : dist anchor y ≤ r)
    (conflict : ∃ g, dist x (move g y) ≤ r) : dist x y ≤ r := by
  obtain ⟨g, hg⟩ := conflict
  have hxy : dist y x ≤ 2*r := by
    have ht := triangle y anchor x
    rw [symm y anchor] at ht
    omega
  have hgu : g = unit := by
    apply Classical.byContradiction
    intro hne
    have hp := displacement g hne y
    have ht := triangle y x (move g y)
    omega
  rw [hgu, identity y] at hg
  exact hg

theorem labels_injective {X G I : Type} (dist : X → X → Nat)
    (move : G → X → X) (unit : G) (r : Nat)
    (symm : ∀ x y, dist x y = dist y x)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (identity : ∀ x, move unit x = x)
    (isometry : ∀ g x y, dist (move g x) (move g y) = dist x y)
    (displacement : ∀ g, g ≠ unit → ∀ x, 3*r < dist x (move g x))
    (anchor : X) (rep : I → X) (label : I → G)
    (near : ∀ i, dist anchor (rep i) ≤ r)
    (clique : ∀ i j, i ≠ j → ∃ g, dist (rep i) (move g (rep j)) ≤ r)
    (packing : ∀ i j, i ≠ j → r < dist (move (label i) (rep i)) (move (label j) (rep j))) :
    ∀ i j, label i = label j → i = j := by
  intro i j he
  apply Classical.byContradiction
  intro hn
  have hc := aligned_conflict dist move unit r symm triangle identity displacement
    anchor (rep i) (rep j) (near i) (near j) (clique i j hn)
  have hp := packing i j hn
  rw [← he, isometry] at hp
  omega

#print axioms aligned_conflict
#print axioms labels_injective
end OrbitPacking
