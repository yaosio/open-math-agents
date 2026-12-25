# Cyclic group reconstruction and partial-code cavity repair
Dec25, no new record.

The (6,3) baseline is a 164-word C5-invariant code: four fixed words
plus 32 five-word orbits. A greedy-colored branch-and-bound stopped
after 2 million nodes with only 11 orbits. Instead the orbit-level
solver computes exact conflict deltas for swapping an entire orbit,
maintains incremental per-orbit conflict counts, and uses tabu
tenures. In 990 steps it reconstructed all 164 words, verified by
scalar pairwise distances and official checker (valid but equal).
Distance histogram 3:2770, 4:3120, 5:5136, 6:2340; color-slice sizes
44,40,40,40. This is the established record, not a new code claim.
Our reconstruction is independently generated from the known C5
structure and matches the histogram of the previously reported code.

The 164 code has automorphism subgroup of size 20 (nine orbits);
every outside word conflicts with at least five incumbent words:
blockers histogram 5:420,6:1772,7:1560,8:180. Exact support-union
search found no gain removing <=10 words in 0.210s, 6838 representative
groups, or <=12 in 10.923s, 47579 groups. Total search-phase timings
include support preprocessing. Higher budgets capped or running.

To improve with C5 symmetry, at least 33 nonfixed orbits are required
(165 words); there can be at most four fixed words. Three bounded orbit
tabu runs reached 33 orbits with just three incompatible orbit-pairs.
These are near-codes only, not valid. At word level there are 25
conflicting pairs involving 20 words. Retaining the 145 unconflicted
words leaves a cavity of 25 possible words; exact SAT at 20 required
refutes in <1ms; independent exact clique search finds alpha=19.
Three sampled near codes all gave same cavity size and failed target.

General partial-code lemma: Let F be ANY independent set, not
necessarily maximal, and target T>|F|. For an inclusion-minimal
set of deletions R leading to a size>=T independent set, every deleted
fixed vertex must block at least two chosen new words. If it blocks
zero or only one, restore it and remove that one new word (if any),
contradict minimality. For every vertex in R choose a pair of
compatible new words it blocks. The union of their blocker sets
equals R. Thus enumerate unions of compatible-pair support masks,
including disconnected unions; no need to enumerate arbitrary
subsets of F. The zero-blocker words form a free pool Z always
available; compute alpha(Z) once, then prune any R if
alpha(Z) + |{w: empty != B(w) subset R}| < T-|F|+|R|.
This is a necessary bound; surviving cavities require exact packing.
The connected-minimal-gain theorem for a maximal incumbent need not
hold when aiming for a larger target from an incomplete fixed seed.

On the 145 fixed-word seed, K=4, the exact search only considered 141
support unions including the empty one, all rejected by the free-pool
alpha capacity bound; no separate clique searches, 0.674s total.
This is for one partial code, not a global impossibility result.
Source orbit_cavity_support.py; larger capped tests not global.

Reproducible timed repeat in an isolated output directory matched the
164-word file byte-for-byte: 0.14045s elapsed, 0.13893s user CPU,
8,704 KiB peak RSS including setup. K5 1491 support unions all
capacity-pruned 2.78s; K6 10,561 unions, 10,556 capacity-pruned, only
5 exact cliques, no improvement. Original 24.35s, skip expanding
saturated masks 10.35s, same result. Independent 400 random exhaustive
small graph controls (60 YES,340 NO) matched the method.
