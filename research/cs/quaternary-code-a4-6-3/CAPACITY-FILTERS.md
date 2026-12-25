# Indexed and cascading exact repair filters
Dec25, no record improvement. These are local-radius lower bounds or
necessary filters, NOT global upper bounds on A_q(n,d).

## Indexing exact capacity
Each outside vertex w has blocker mask B(w) on incumbent C. For
deletion mask U, the eligible-word count is
c(U)=sum_{B subset U} multiplicity(B). Index every B of size>=3 by
its first three blocker IDs. For U, visit each triple of U once and
check remaining bits of each bucket entry; handle masks smaller than
three separately. This counts each eligible word exactly once.
On 10,000 identical sampled masks of the 76-word code:
- K11 compact submask hash 1.26138s vs triple index .0569961s, 22.13x.
- K12 1.65266s vs .0348889s, 47.37x.
All individual counts compared equal. Timings are for this capacity
component only, not whole search.
If a support mask U is saturated (|U|=K) and c(U)<=K, no gain
can contain U, so reject even before canonicalization or dominance.
Also skip support checks on any surviving saturated mask and test its
exact clique directly. Full K10 search went from 68.7889s (earlier
precompute) to 9.0559s (indexed early capacity; 24,219 groups), then
6.45326s with support-mask triple indexing. K9 3,199 groups/1.163s.
All no gain; exact scope same incumbent/radius. Early K10 preprocess
rejects 571,634 support-combination tests (not necessarily distinct masks).

## Missing-blocker histogram
For U fixed, put f_U(S)=number of candidates with B(w)\U=S.
Then c(U+T)=sum_{S subset T} f_U(S) exactly. This is a truncated
zeta transform for small remaining deletion budget. Index a blocker
pattern B under B\{r} and B\{r,t} (record missing r/t);
enumerate submasks of U once, retain recorded missing blockers
only outside U. This computes capacities of all one/two-step
extensions simultaneously, without separate expensive support scans.
Directly test only extensions whose capacity exceeds their total
deleted size. Independent 180 exhaustive small Hamming-graph
controls pass for each successive version.
For 76 K11, previous run expanded 300k masks in 761.7s and was
UNKNOWN. Penultimate method completed exact no-gain in 86.5683s,
131,086 representative groups. Two-step tail version exact in
52.3084s, 130,370 groups; all timings measured wall time including
support precompute. After Hall filter exact in 44.4171s, 130,327
groups; after additional candidate-tail filter 43.2372s, 130,183
groups. More aggressive prefiltering of every near-saturated support
mask proved too expensive (capped) despite reducing raw supports;
do not claim a win for that variant.

## Watched compatible supports and Hall matching
If X is inclusion-minimal gain and R=B(X), every nonempty S subset R
has |N_X(S)|>=|S|+1 (otherwise remove N_X(S) and restore S).
For w in X, its blocker subset B(w) has w as a neighbor of every
nonempty S subset B(w). Thus after excluding w, Hall's condition
guarantees distinct compatible selected partners matching every
blocker in B(w). Every such partner has combined blockers <=K.
A candidate pattern that fails the necessary matching can be peeled.
Pattern-level implementation intentionally overapproximates by giving
another pattern capacity equal to its number of live words if any
compatible pair exists (self pattern at most multiplicity-1).
Overapproximation cannot discard a real solution. Recheck only watched
matching owners if a pattern is peeled. Arc consistency (each blocker
needs one compatible partner) is a weaker related test.
At K11, watched Hall peeled 20,040 words of 61,985; matching pass
4.04083s, same exact fixed point with symmetry quotient 0.153263s,
27x faster in matching phase. Symmetry representatives 2,569 vs
61,333 patterns. K9 could peel 36,449 words, K10 32,408, K12 9,236.
Normal group action preserves blocker sets and compatibility; quotient
live status by entire pattern orbit. Source support_hall_filter.cpp.
All independent Hamming controls match after integrated Hall+tail
filter. General strict Hall argument is standard, not claim of new
theorem in graph theory.

## Candidate compatibility capacity and fractional/histogram upper bounds
Fix a candidate w with B=B(w). Any minimal gain containing w must
include at least |U|+1 words for actual deleted U=B+T; all other
words compatible with w and B(v) subset U. For a pattern with
multiple words, overapproximate by counting all words of every
pattern that has any compatible pair with this pattern, and count
the entire own pattern. Compress partner counts into weights
f_B(S) keyed by missing blocker set S=B(v)\B. A necessary condition
is some |T|<=K-|B| with sum_{S subset T} f_B(S)>|B|+|T|.
If no such T exists, peel w's entire blocker pattern orbit.
Initial exact one/two/three-missing index passes remove additional
10,436 (K11) and 15,489 words (next 3-missing) from Hall-filtered
pool, leaving 16,020. K12 analogous leaves 31,509.

For larger remaining budget, the following cheap bounds are valid:
* In a minimum-cardinality successful extension, each deleted new
  blocker must occur in eligible missing masks of total weight >=2.
  If its total possible incidence weight <=1, peel it and its masks,
  since restoring it loses at most one candidate and saves one deletion.
* Distribute every mask's weight equally among its elements. For any
  selected T the sum of allocations on T upper-bounds the total
  weight of masks contained in T. Subtract one per chosen blocker;
  top r positive net allocations bound all extensions of size<=r.
  Integer LCM scaling avoids floating point.
* For a chosen partial extension, discard masks touching excluded
  vertices, subtract selected vertices, and aggregate masks by residual
  subset. For extension size h, at most binom(h,l) DISTINCT residual
  l-masks can be contained, so summing the largest such weights in
  each length class yields a valid capacity bound. Check every h<=r.
  At remaining budget <=2, the residual histogram gives exact
  capacity over all one/two additions. Branch caps KEEP the candidate.
These are generic weighted subset-union upper bounds, not tied to
Hamming distance. Integrated 180 independent exhaustive randomized
Hamming controls passed for Hall+candidate-histogram pipeline.

K11 histogram filter from 16,020 candidate words leaves 1,572 in
3.20086s (no cap); K12 from31,509 leaves6,120 in11.9056s (no cap).
Further alternating Hall and histogram with maximum missing8
removes all remaining 1,572 words at K11 in5.376s (8 per-candidate
caps were kept, then later removed as other patterns died).
The final connected-union search had ZERO groups, exact no gain,
0.0177s final search (not total preprocessing). This is a complete
local refutation via necessary fixed-point pruning, not a global
refutation and not a positive code. All file comparisons and initial
candidate population are archived or reproducible via source.

15:42 UTC: K12 (8,5)76 completed exactly. Cascade after the 6,120
word histogram result left 1,572 words (the EXACT same set as K11's
pre-final pool, all 240 four-blocker and 1,332 five-blocker words).
Final exact support/tail2 search: 59,737 representative unions,
no saturated viability, 6.20041s (second repeat5.73232s). Total
preprocessing longer because 126 candidate histogram nodes hit
a cap and were kept; absence of gain still completely verified
by subsequent uncapped local exact search. K13 staged Hall+tail2+
tail3+histogram (5 missing) reduced 64k to 16,020 words, same
pool as K11's three-missing stage. Raising missing budget6 did not
finish within110s, final radius13 search capped, UNKNOWN. Do not
imply exact K13. The 76 code has no nontrivial equal-size exchange
within K9,10,11 under exact pair-support/tail2 search; no strict
Hall used for neutral exchange (not valid there). Minimum outside
blocker degree4 ensures nontrivial inclusion-minimal neutral move
has >=2 candidates, so the two-support condition remains necessary.

Generic 512-bit version transfers to arbitrary incumbent size <=512;
180 independent controls pass. On (8,4)352 K13 candidate pool
63,600 ->37,704 by Hall, ->33,744 by histogram, then fixed point.
Hall matching phase .0124s over222 symmetry representatives,
histogram .211s over125 tests; orbit indexing overhead excluded.
This is a prefilter, NOT an exact K13 impossibility.

Binary gain SAT on the low-blocker 1572 candidate pool plus 76
incumbent: explicitly chosen outside words > removed incumbent
words via balanced binary adders instead of huge sequential
cardinality. 75,404 vars/297,815 clauses vs direct 193,496/511,809
for <=16 removed baseline. Exhaustive 3844 comparator assignments
pass. Both methods capped UNKNOWN for broader repair; no solution.
Guided pool tabu best4 conflicts at target77; no gain.
