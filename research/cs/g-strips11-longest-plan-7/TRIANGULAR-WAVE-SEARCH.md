# Restricted search around the sharp two-token wave
Dec25, after the D2 theorem.

Fix positive chain P1→P2→...→P7, choose a permutation of the
six negative literals N1..N6 for a directed negative chain,
and use N7→P1 as the only negative-to-positive bridge.
Choose the single positive-to-negative bridge P_a→N_b arbitrarily
(49 choices). Permit optional same-sign chords going backward
along either chain (21 positive and 15 negative candidates).
The 2026 published 50 example is in this family: negative order
N1,N6,N5,N4,N3,N2, cross P2→N7, seven backward chords. Independently
checked exact published starting eccentricity 50 as a regression
control (an exploratory seed accidentally included an eighth
chord; this reduced its eccentricity to 22, caught and corrected).

## Exact restricted enumeration

All 720 relative negative chain permutations, 49 bridge choices,
up to four optional backward chords, and every reachable goal from
normalized start zero: exact scalar packed BFS tested
2,228,600,880 parameter choices (canonical semantic duplicates
possible), eight worker logs complete, maximum 34. Largest worker
wall 133.616 s. This is only the named chain family and start zero,
not unrestricted 7-variable search.

Vector variant evaluates seven bridge effect locations simultaneously
in AVX-512 lanes for a fixed base/chord set and bridge guard. It does
not skip chord descriptions made redundant by an unconditional
bridge, so describes the same family with a slightly different
evaluation count. Identical permutation0, up to four chords:
scalar3,095,279 choices/0.794s, AVX3,268,888 descriptions/0.226s,
both exact max30. Same semantic family ~3.5x faster, NOT identical
individual candidate sequence. 800,000 independent lane checks
in progress. Cap5 all720 relative orderings launched only after
benchmark, bounded restricted search on affordable resource scale.

## Constructive heuristic

Three runs 8M mutations after correcting the published seed:
5,365,671 / 5,364,838 / 5,365,706 distinct parameter keys,
best50 from normalized zero and from the selected all-start
subsample (1,086 / 1,136 / 1,204 full-start passes).
No51. The operations change relative chain ordering, switch
bridge endpoints, add/delete chords, and recombine the two
same-sign chord sets. No claim of exhaustive coverage or
new global maximum. The quality-diversity pool stores different
diameters, reachable counts and structural types.
