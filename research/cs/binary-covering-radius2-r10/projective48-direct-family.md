# Direct projective support family for the forced-triangle quotient

This is a restricted constructive search for a 50-point difference basis (=49 parity-check columns). It does not prove the unrestricted nonexistence of such a basis.

A forced unique triangle gives a quotient F2^8 with a triple root and 47 singletons. Consider directly constructing the unweighted 48-point support U as a union of 16 scalar orbits of F4^4, then translating a chosen root r∈U to0. Every projective direction must already have at least four unordered representations per physical nonzero vector. Indeed, if the common scalar-orbit multiplicity is less than four, each of its three nonzero physical vectors q must belong to U+r (only those directions gain capacity from the two extra root points). The projective direction cannot be r, since then r+r=0 is absent from U. Otherwise the four points r and r+λq for λ≠0 give four distinct selected projective points on the line through r and q, excluding the q direction. Each of their six projective pairs has one pair of nonzero scalar lifts summing to q for a fixed representative q. Thus m(q)≥6, a contradiction.

Consider additional non-scalar F4-linear order-three symmetry. It is diagonalizable over F4 and, up to permutation and scalar multiplication of eigenvalues, has eigenvalue multiplicity type (2,1,1), (2,2), or (3,1).

- Type (2,1,1): exact weighting of projective orbit pair-difference contributions plus subset recursion, 986,310 supports tested, zero capacity-valid.
- Type (2,2): same exact recursion, 3,464,100 supports, 2,700 capacity-valid. Mark the root projective point (there are 43,200 marked supports); blockwise GL2(F4), block exchange, and Frobenius collapse them to six representative classes with orbit sizes 3×3600 and 3×10800. They are real feasible quotient supports, not full 50-point bases. Exact two-bit lift of the six: two classes have 22 free first-bit variables, 4,194,304 assignments each, 72 survive each; all 144 second-bit affine systems are inconsistent. The remaining four have 16 free first-bit variables, 65,536 assignments each, all fail first-bit capacity. Complete finite replay, no cap.
- Type (3,1): use W3×F4, whose four slices consist of A0 and three copies of A1. A1 consists of m scalar orbits, plus optional zero (e=0/1); x=|A1|=3m+e. Cross-shift total capacity requires x(48−2x)≥256 (divide total pairs between distinct F4 slices equally among three nonzero shifts, each requires64×4 pairs), hence 8≤x≤16. For m=5, A0 has at most one scalar orbit, so all but at most three nonzero directions in W3 require A1 multiplicity≥2 to reach four using A0 and three copies of A1. At least 120 pairs would be needed even ignoring the other three; if x15, there are only105 pairs, or if x16 A0 empty and at least126 needed versus120. Thus m=3 or4, and A1 orbit shapes under projective GL3/Frobenius reduce to two and three classes respectively. 363,033 A0 choices tested via exact count inequalities, 12 passed cross capacity, none passed internal capacity.

This excludes the entire scalar-invariant projected support family with an additional non-scalar F4-linear order-three symmetry. It leaves scalar-invariant supports without such an additional symmetry and all more general quotient supports open.

Root's independent full regeneration and lift replay: projective48-root-replay.log. Source:
- agent_projective48_orbits.py and agent_projective48_22_orbits.py: exact orbit contribution tables.
- agent_projective48_enum.cpp: exact weighted orbit enumeration, no subset caps.
- agent_projective48_22_root_orbits.py: exact marked orbit partition and representative extraction.
- replay_projective48.py and triangle_quotient_*.py: exact lift.
- agent_projective48_31.py: 3+1 slice classification and count tests.
