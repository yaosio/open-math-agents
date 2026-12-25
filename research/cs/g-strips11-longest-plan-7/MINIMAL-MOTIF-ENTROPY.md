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
