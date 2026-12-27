# A necessary global multiplicity cap for a hypothetical 50-point difference basis

Let A be a 50-point subset of F2^10 such that each nonzero group element is the sum of two distinct points of A. Let m(g) count unordered pairs of sum g. Then m(g) <= 10 for every nonzero g.

The previous global cap11 proof excludes m>=12 (see prior multiplicity12 documentation and exact rank8/rank9 certificates). To exclude 11, quotient by g. Eleven double fibres D have affine rank at most9 and the residual histogram R has mass82. All prior small-rank D cases are excluded (see A50-T11-RANK8-EXCLUSION-PARTIAL.md); A50-T11-RANK8-COMPLETE.md closes every rank8 case. For rank9, A50-T11-RANK9-NONZERO-CENTROID-EXCLUSION.md excludes every nonzero projected centroid (36 normalized cases), and A50-T11-RANK9-ZERO-CENTROID-CLOSURE.md excludes all remaining relation weights4,6,8,10. All final certificates have independent exact integer replays. Thus m(g)=11 is impossible as well.

This theorem is a structural reduction of the 49-column existence problem; it does NOT establish whether A50 exists. The exact bounds on the covering-code optimum remain 49–50. All computations can be reproduced from the archived sources and logs.
