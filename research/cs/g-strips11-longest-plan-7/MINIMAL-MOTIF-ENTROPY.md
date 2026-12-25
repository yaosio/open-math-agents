# Reach-minimal local motifs, exact tensor joins, and projection counts
(Dec25 around 12:19 UTC; global positive target remains open.)

## What the bound represents

If an original graph has a reachable pair of distance at least 51,
choose a length-51 subpath of a shortest path, normalize its start to
zero, and delete actions while preserving reachability to the endpoint.
Distances never decrease under deletion. The resulting canonical graph
is inclusion-minimal for reachability. It still has a reachable odd
endpoint at distance >=51. Thus searching just these representatives
loses no possible original witness. A count of candidate representatives
is not a count of original graphs whose maximum distance is proven
<=50. It must not be interpreted as a global solved percentage.

A conditional rule inside a variable subset is semantically redundant
if all its allowed local state transitions are reproducible by other
rules within that subset. For any full state, keep the outside variables
frozen and replay the local replacement path. Removal preserves full
reachability, so no reach-minimal witness can contain this local motif.
The event is upward closed in selected action rules. This criterion is
stronger than the simple three-flip macro but is still cheap for triples.
Previously proved literal-complete SCC corridor or strong controlled
triple events independently exclude a 51 witness. Combine those events
with local rule redundancy, using the appropriate normalized goal
projection for the corridor event.

## Exact local motif data

All 1,000,000 canonical three-variable local graphs enumerated:
782,000 contain a locally redundant action; 788,823 contain a
redundant action OR a strong local triple. Independent direct explicit
adjacency/Floyd closure verifies both counts and full-graph weighting.
For goal-specific corridor union use the previous exact reachable SCC
test. The resulting 17,248 inclusion-minimal forbidden patterns
(size profile 432 of size4, 14,473 size6, 2,211 size7, 132 size8).
All 1,000,000 immediate-subset monotonicity checks pass. For a local
triple goal, if one of the corresponding selected-rule patterns is
present, it cannot occur in a minimal candidate witness.

Local4 exact counting: each variable has 28^2=784 possible signed
row pairs. A 4-variable graph has four triple constraints. For each
pair of variable row choices, precompute a bitset of allowed choices
of the third variable's pair (using projection to the appropriate
three-variable motif table). Enumerate first three choices satisfying
one constraint and intersect three bitsets for the fourth variable.
AVX512 bitwise intersections and popcounts evaluate the remaining
choice domains without enumerating full graphs. Exact count of
goal-independent valid local4 graphs = 5,940,617,663 out of
377,801,998,336 canonical local graph choices, in ~1.18s wall.
Independent direct 784^2 completion enumeration for40 selected pair
choices verifies the conditional weights. For all 16 possible local4
goal masks, exact raw valid counts depend only on weight:
0: 5,008,388,700
1: 5,012,824,650
2: 5,024,854,545
3: 5,041,423,401
4: 5,059,580,187.
Exact local raw, fixed-row and unconditional-flag totals are audited.

A separate exact overlapping-block join conditions on a shared
variable's two signed rows. Two four-subsets overlapping in one
variable have 3,464,821,121,182,809,773,667,275,748,127,185,279
full labeled graph assignments passing both local quartets, about
0.02839% of the unrestricted labeled graph count. Add cross triples
in the 3x3 grid across the two halves by projecting local conditional
counts to cross-guard digits. Tensor contractions give exact one
cross valid count 1,918,500,638,092,631,829,829,420,983,679,701,204,
two cross valid counts 1,148,152,063,155,651,908,235,702,818,580,015,027
(sharing one outside variable) and
1,028,645,424,157,343,366,110,680,486,907,846,893
(disjoint outside variables). Independent relaxed contractions recover
the one-cross or base count exactly. Conditional second moment of
the nine bad cross events bounds all nine passing by
507,185,238,538,189,180,379,823,918,594,135,683 labeled graphs;
the discrete polynomial improves it further. Goal-conditioned
quartet and cross joins give graph-goal orbit bound
2,351,394,828,231,148,719,027,139,546,292,677.

## The stronger overarching entropy argument

Encode a canonical seven-variable action graph by 14 unconditional
flags and 84 ternary conditional guard slots (one slot per signed
effect row and other underlying variable). Unconditional rows have
their conditional slots zero. Projection onto four variables
retains the four variables' signed flags and their internal guard
slots, and is exactly a canonical local4 graph. In the family of
all 35 four-variable projections, every unconditional flag appears
20 times and every conditional slot appears 10 times.

Shearer's projection/entropy inequality (a standard general
counting theorem) gives |F|^10 <= product_S |proj_S(F)|.
Every minimal candidate witness has locally valid motifs on all
projections. By exact local4 counts above, for any fixed normalized
goal g, |F_g|^10 <= product over all |S|=4 of valid4(g restricted S).
Integer 10th roots give exact upper bounds of ~8.91e33,8.98e33,
9.08e33 labeled minimal graphs for goal weights1,3,5.

Further condition on the **entire 14-bit unconditional flag set**.
Then apply the same entropy argument to just the ternary conditional
slots, all covered exactly10 times. Each local4 projection uses the
exact valid count for its projected flag set and goal. Sum the
integer root bound over all 16,384 flag sets. Exact labeled upper:
weight1: 4,301,277,037,715,084,231,644,625,823,749,205
weight3: 4,338,641,757,260,797,045,179,844,057,145,635
weight5: 4,394,592,783,279,379,632,183,486,820,827,860.
A separate conditioning on one entire variable's guard rows was
weaker; do not add overlapping bounds. A 5-variable upper from
two overlapping4 blocks also did not beat the four-projection
Shearer bound, demonstrating that one extra local projection is
not automatically stronger.

Count **normalized graph-goal representative orbits**, using
Burnside on the actual invariant family of minimal qualifying
witnesses (variable permutations fixing the goal, normalized
time reversal). Bound the identity fixed-set term by the label
upper above; all nonidentity fixed counts by the previously
verified full-graph Burnside counts. All-ones goal independently
refuted. Result:
**27,232,871,225,986,108,582,782,425,665,445 candidate orbit upper**
out of 77,488,897,829,587,464,935,245,056,106,988,567,024 original.
Remaining fraction <=3.5144223222630256e-7 =0.0000351442232%.
That is about **395.3x smaller** than the previous rigorous
remaining upper of 10,765,458,379,194,651,142,704,069,268,316,895.
It is a rigorous *upper* on necessary representatives, NOT actual
remaining graph count, not a near-completion claim. Absolute
size remains far too large for brute force.

## Constructive use and measured outcomes

Exact conditional join sampler: sample a shared row pair by
conditional quartet weights, sample each quartet from its
weighted factorization, fill external ternary guards. Only
1/100,000 approximate-uniform conditional samples passed all35
triple motifs (max distance9). Repair by deleting a witnessed
locally redundant rule preserves global reachability; repeatedly
repairing sampled graphs made 110,501/200,000 pass all35
constraints, 3,473,252 deletions, observed diameter max15. Then
greedy largest-distance action deletion preserving a chosen
endpoint: 2,737/5,000 repaired eligible tasks, 1,249,074 BFS,
max18. These are heuristic tests, no global inference.

New CSP row mutation: fix six variables' two signed guard rows,
solve 15 local triangle constraints for the last variable's
six neighbor digit pairs with MRV forward-checking. Starting
from eligible high49/50 graphs, this generates only all35-valid
mutations instead of wasting samples on forbidden motifs. Three
200k-attempt portfolios, tested ~191k per run, accepted high50
baseline but no51; no false record claim.

Minimal motifs used as SAT clauses (35 triples × local minimal
patterns) and in exact deletion propagation from mandatory
singleton guards. Same saved goal31 frontier, 500,000-node
calibration: motif version deleted217,913 additional possible
rules and made2857 direct cuts, remaining71 checkpoint states
vs83 without motif. Runtime12.643s vs11.497s (slightly more
per-visit cost); capped UNKNOWN in both, not a complete speedup
or full proof. Targeted further experiment only if justified.

## Five-variable conditional projection (12:26 UTC)

Two quartets overlap the first three variables (seven distinct triple
constraints). Add an eighth cross triple containing one shared and both
outside variables. The local4 boundary tensor retains the projected
triple row-pair choices, two guard digits of the chosen shared variable
toward its outsider, and two outsider-to-shared digits. Contract the two
tensors with the exact 3-variable compatibility counts for the remaining
two outside-to-outside guard slots per signed row. All shared unconditional
flags must coincide. Dropping the eighth constraint reproduces the previous
overlap-three exact count (e.g. 17,157,250,045,685,920 for both goal-zero
quartets); with it, 8,768,826,992,513,046 candidates. All 18 goal
placement types evaluated. Condition on all 10 local unconditional flags;
take the smallest count across all equivalent permutations of each flag
stratum, then sum integer tenth roots of the products of the 21 five-subset
projection counts over all 16,384 global unconditional flag assignments.
Each ordered conditional slot appears exactly 10 times. Burnside with the
same independently checked unrestricted fixed-set terms yields:
**16,390,897,084,178,222,111,217,440,986,008** necessary normalized
candidate orbit upper (2.115257481e-7 of original, or 0.0000211525748%).
This is a further 1.66-fold strict improvement over the four-subset bound.
Still nowhere near a feasible exhaustive global search. No witness yet.

The sources and logs may be recovered from the archive chunks:
`cat archive-1223/minimal-motif-sources-1223.tar.gz.part* | tar -xz`.
The new five-projection computations are separately archived under
archive-1227. Generated large boundary tensor files are not stored because
they can be regenerated from the sources.

## Exact four-variable semantic redundancy (12:29 UTC)

The triple filters miss many four-variable replacement paths. Uniform
local4 samples (100,000 per target weight) showed 73.2–73.7% of
triple-valid quartets have a further redundant rule. This motivated
an exact local enumeration, not an extrapolated statistical bound.

Sort the four variable row-pair signatures (each signed row's counts of
positive and negative guards, or unconditional). Signatures are invariant
under variable permutations, so enumerate only the sorted order. All
permutations of these sorted graphs recover labeled graphs with
multiplicity equal to the product of factorials of signature ties.
We accumulate counts by tie pattern, local goal and unconditional flags,
then restore the full labeled histogram. The exact pre-filter histogram
matches all 16 prior independently computed quartet flag histograms,
not just the total.

One pass tested 269,280,707 sorted representatives and retained
66,973,871 in 8.700 wall seconds on the cloud PC. Every retained graph
passed the triple filters for at least one local goal and had no
semantically redundant local rule. Labeled counts by goal weight:
0: 1,339,867,817
1: 1,340,942,546
2: 1,342,322,012
3: 1,343,832,911
4: 1,345,303,351.
The exact four-variable count is about 26.8% of the prior quartet count.

Condition on all 14 unconditional flags and use these exact new
four-variable projection histograms in the previous Shearer argument.
The resulting rigorous minimal-representative orbit upper (all normalized
odd goals other than already excluded all-ones) is
**240,430,494,817,927,790,309,859,492,974**.
Fraction 3.10277345e-9, or 0.000000310277345% of the initial normalized
unrestricted graph-goal orbit count. 68.17-fold stricter than the prior
five-variable upper; roughly 44,776-fold stricter than the original
unrestricted-structural bound. Still ~2.4e29, not tractable by brute force;
no positive witness found. This is not an exact global survivor count.

Reproduce: compile minimal_four_redundancy_exact.cpp with
-O3 -march=native -pthread; run with 8 workers; then run
minimal_four_exactred_entropy.py. The input triple-goal validity
table is generated by minimal_triple_goalvalid.cpp.

Motif mining: 367,027 sampled four-variable redundancy graphs minimized by
deleting rules while retaining redundancy. 3,991 distinct signed-permutation
orbits, 1,530,048 labeled motifs; sizes 5--12, with 3,350 orbits of size8.
Each minimized representative was independently replayed by explicit Floyd
closure, including every single-rule deletion to establish inclusion
minimality. This is a sampled library, not exhaustive motif enumeration.
Regenerate with minimal_four_redundancy_sample.cpp and
minimal_four_forbidden.cpp; do not submit millions of clauses to Lean/SAT.

Direct four-motif mandatory rule propagation uses exact local replacement
checks with a cache, including one-rule extensions. Same starting83-state
checkpoint, both cap50,000 nodes: baseline triple-motif1.281 seconds,
191 triple cuts; new 2.034 seconds, 310 motif cuts of which162 direct
four-cuts and27,388 new rule deletions. Search trees diverge and both are
UNKNOWN; no measured end-to-end speed win yet.

A generic local4 boundary tensor was computed from the same exact sorted
representatives and all variable permutations (24.82s); 205,748 boundary
triple types, 1,386,759,977 distinct eligible local4 graphs across any
goal. Two overlapping exact4 blocks plus the eighth cross triple produce
1,437,014,588,806,193 raw local5 candidates, 1,414,221,227,993,649 after
flag-stratum permutation minima. Alone the generic five-variable bound is
weaker than the goal-specific exact4 bound. Per-stratum minima of both
improve it only 0.0001396%, to 240,430,159,252,621,330,080,985,957,529.
Do not spend further time on this particular weak join.

Three heuristic 200k CSP row mutation runs, filtering every output for
local4 semantic redundancy: 62,542 /63,411 /63,122 distinct valid
candidates, best50 in each, no51. Early partial-CSP quartet pruning
implemented separately for investigation.

## Source-block activation, disjoint-plan filters and fractional covers (13:45 UTC)

The exact D2 theorem (TWO-TOKEN-BOUND.md) implies every long
reachable target needs ≥3 source SCCs of its induced target-literal
graph. Additionally at least one source SCC must consist entirely
of initially false target literals: otherwise choose an initially
true representative from each source and establish all targets via
a spanning forest in ≤n moves. Restrict the 1,701 chosen triple-source
partitions to those containing such a source. For normalized goal
weights1/3/5 the counts of source partitions become301/1061/1701.
The exact target-edge local4 histogram conditioned on unconditional
flags was computed using a canonical tuple quotient (all marginal
histograms match independent preceding counts). Combining the
source-count and initially-false-source restrictions with entropy
and normalized reversal gives upper212199507140511841341353892258.

Additional necessary condition: for any complementary variable
partition into blocks sizes4 and3, not both induced projected
targets may be reachable. Otherwise execute the two independent
local plans, length≤15+7=22. In particular if all mismatched
coordinates are in a quartet (weight1 or3), its local target must
be unreachable. Exact local4 reachability flags hist counted in
same sorted enumeration; local3 exact1M. Apply quartet-specific
unreachable counts and also Shearer over 35 joint 4+3 projections,
each conditional slot appearing 15 times. Min by global flag
stratum and reverse; upper191698337334007929488646159660.

General fractional projection cover: solve a tiny linear program
with log of exact projection counts as objective, and a weight
covering each of21 unordered variable pairs (each covers both
ordered guard slots). Available constraints are 35 quartets,
35 triples and35 joint bipartitions. LP proposes weights only;
round to rational weights, check all coverage inequalities
EXACTLY, calculate product of integer counts to integer powers
and verify integer-root inequality. Thus no trust in floating
point solver. All1596 flag-group exact cover witnesses can be
independently replayed. Combined with earlier source inequalities
upper188323793698061540677178359226.

Final refinement: exact local3 validity additionally excludes
target-dependent two-variable literal-complete SCC corridors,
a pair controllable in both contexts of third variable, and
both direction unconditional on one bit. Exact local4 also
excludes pairs controllable in all four contexts of the other
two variables. New local4 count still ~1.30B; recompute local
reachability and fractional covers. Upper184183823063295004831371521272
(2.3769059597201855e-9 of initial raw count). The refined bound alone
need not combine every previous source filter. Use further
per-flag minimum if available. These are rigorous bounds on
necessary minimal representative families, not actual survivors;
still intractable for global brute. No 51.
