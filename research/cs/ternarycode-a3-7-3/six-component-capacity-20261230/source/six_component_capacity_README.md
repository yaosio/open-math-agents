# Full-six component capacities (A_3(7,3), target 100)
For a connected component of full-six fibers in a three-coordinate prefix
projection, with an edge, the possible four-coordinate tail sets must be
one of the three sets S,A,B (up to a common tail isometry). A length-two
prefix path sees three distinct sets. This is the already independently
enumerated full-six adjacency catalog. An external cell at prefix distance
one from a color requires intersection with its common distance-at-least-two
pool; at distance two it must exclude that color's six tails. Taking the
strongest constraint for each color gives a 27-state capacity table.
The sorted states 122/222 have the *same* three available tails
{15,49,56}, pairwise distance four; state 112 has capacity five. Two
122/222 cells within prefix distance two have joint occupancy at most three.
Two 112 cells restricted by the same adjacent color cannot both contain
five tails, since the six possible size-five cliques in that pool intersect.
These statements are invariant under common tail isometries and color
permutation; the table was independently checked by a separate enumerator.
For greater-than-six cells, selecting any six tails gives the same necessary
inequality, so the global CNF clauses are valid for occupancy >=6.

Local U12 geometry (heavy prefixes 000,011,022 all size seven):
mass58 (deficit14 from 72) has 115,483 canonical relaxed occupancy
profiles before ring/path constraints; 101,282 after those constraints;
59,746 after the component capacities and pairwise constraints. None of
these counts asserts existence of a full 100-word code.
The exact search was resumed from the verified sequential prefix:
30,764 old completed +8,099 structural ring exclusions;
29,605 ring-residual completed +14,700 component-capacity exclusions
+32,315 residual =115,483. Logs must be checked for completion before
asserting branch exclusion.
