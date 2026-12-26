# Two-bit projection lifting from forced unique triangle

Any 50-point difference basis in F2^10 has three points whose three pairwise differences are globally unique (Mantel argument in unique-tetrahedron-forced-quotient.md). Project along their affine direction plane H: the forced pattern is one triple fibre and 47 singletons in F2^8. This gives a new constructive search representation. We tested it on the fixed 7-hole near-code, not the full space.

For each candidate triangle span in the 7-hole seed, root triple fixed tags 0,1,2. Every nonzero quotient difference needs four distinct lifts. A necessary capacity test is that the sum of original pair multiplicities in each H-coset of differences is at least4. Only cosets meeting a missing difference need checking. Of 8,260 unique triangle spans, just 51 passed. Assign two bits to each singleton. Every quotient difference with exactly four pair representations forces their tag XOR to be zero, one linear equation for each tag bit. A quotient-affine gauge (linear function vanishing at root0) fixes tags on eight independent projected singleton positions. Exact GF(2) elimination then leaves 6,7 or15 free bits for the first tag.

For each free first-bit assignment, a quotient difference must have at least two pairs of each first-bit value. Otherwise the two second-bit values cannot both occur for that first bit. Test all 102,912 first-bit assignments: zero survivors. Straight Python evaluation took3.088s; an exact bit-parallel truth-table approach (all values represented in one arbitrary-size integer, XOR linear expressions, threshold counts via bitwise operations) took0.128s on the same data, ~24× faster.

If first-bit capacity passes, any group of exactly two edges with equal first bit forces their second-bit parities to differ. Gaussian elimination on the resulting affine system, then exhaustive remaining free second bits, tests the full lift. A group with three or more edges must contain both second-bit values. This tests every possible lift of the projected pattern, not just the original tags.

Single projected replacements: exact intersection of deficit candidate sets gives60 profiles; bitparallel screening of 4,137,888 rejected first-bit assignments and96 residual inconsistent linear systems closes them all, 1.707s (earlier scalar pilot 30s left3 free20 cases unresolved).
Two projected replacements: exact necessary bitset coverage filter on each of 1081 removal-pairs, then multiplicity check. Across51 projections, 1,287 distinct compressed candidate profiles. All first-bit truth tables up to22 free bits were completely checked: 80,804,364 bit0 capacity failures, 1,488 bit1 contradictions, 36 residual systems with2 free bit1s; all residual lifts fail at least one direction. Total tag-screen time16.83s. Exact scoring of the 144 residual lifts found best36 missing directions, not an improvement over the seed. (A separate preliminary d≤20 run left9 cases; the d≤22 final run resolves all of them.)
Three replacements under investigation only for the three projections with the most two-neighbors, not the full 51-family or an unrestricted search.

Source scripts:
- triangle_quotient_lift.py: classify unique triangle spans and prepare affine tag constraints.
- triangle_quotient_replay.py: scalar exact lift; triangle_quotient_bitparallel.py: parallel first-bit truth tables.
- triangle_quotient_neighbors.py, triangle_neighbors_bitparallel.py: exact one replacement.
- triangle_projection_two.cpp and triangle_two_replay.py: exact two replacement and lift screen. Compress each quotient into F2^8 and use a fixed 2-bit root plane for lifting.
- triangle_two_score.py: actual missing-direction score of residual candidates.
- triangle_projection_three.cpp: exact score-bound pruning on three projected replacements.

These are deliberately scoped checks around fixed projections of one near-code; they establish no global construction impossibility or optimum.

Three projected replacements in the three most fertile two-neighbor projections: each of the three 16,215 removal triples had its candidate additions screened by a sorted deficit-coverage upper bound (plus three possible mutual differences), then exact residual counts. Each produced906 projected neighbors in0.76–0.94s. Across all2,718 distinct profiles, exact tag-screening checked156,387,864 rejected first-bit assignments, 4,440 inconsistent second-bit systems and144 systems with two free second bits. All fail full lift; run33.33s, no caps/unresolved. The scope remains those three fixed projected neighborhoods, not the complete candidate space.

Limited alternative-seed test: 12 independently seeded 40,000-iteration additions-first runs (same Wu seed, heuristic prospective deletions) gave four 7-hole, five 9-hole, two 14-hole, one 20-hole near-codes. Exact original-projection lifting of all 11 seeds with ≤14 holes took7.71s, no valid lift; all four 7-hole seeds had identical triangle-span counts and screened exactly102,912 assignments with no bit0 pass. All five9-hole seeds likewise had identical 7,416 spans,120 eligible projections and 1,924,656 bit0 failures, 408 bit1 contradictions, 56 residual systems. This indicates a repeated geometric plateau, not proof of affine equivalence or global impossibility. We therefore do not keep raising local random or swap limits.
