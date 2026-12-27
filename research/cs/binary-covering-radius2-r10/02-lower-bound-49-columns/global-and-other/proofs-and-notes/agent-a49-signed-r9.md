# Signed 16/33 split, four-plane rank9 obstruction

In the signed case T33 has no zero and T*B=1+B, where B16,T33 are
subsets of F2^9. As in universal-lower-bound.md, the graph on B
whose edge differences belong to T has exactly four components,
each an affine2-plane with square edges alongside two generator
directions. Label the four components, and within each label its
points 0,1,2,3 with diagonally opposite indices summing by XOR to3.
Thus the forced T generators in that component are its label0+label1
and label0+label2 point differences.

Suppose B has affine rank9. The space R of all affine binary
relations among its sixteen labeled points has dimension
16−(9+1)=6. It includes the four independent all-ones vectors on
the four plane blocks. Write R as their span plus two additional
relation rows a,b. Equivalently, in each block record an ordered
pair of 4-bit masks modulo all-ones (complement masks independently
in each block). There are eight local masks represented by 0..7.
Relabeling points preserving the specified diagonal is the
eight-element group of index permutations p with p(0) XOR p(3)=3.
It acts on the ordered local mask pairs. Enumerating 8² pairs
gives 19 canonical marked block types.

The four block types can be sorted as an unordered multiset;
then canonicalize the basis of the two-dimensional extra relation
space under GL2(2), six transformations. This exhausts every
possible R up to marked plane labeling. Require each additional
row even, R dimension6, no relation of weight2 (distinct points).
There are 321 survivors. For each R, construct the canonical
affine realization by taking nine independent rows of R^perp
modulo the all-ones row as point coordinates. Since R is the full
affine relation code, this realization is affine-equivalent to
any original configuration with that relation code. Independent
translation of B is harmless.

For each of these 321 shapes, the eight indicated generator
differences (deduplicated if equal) form the forced subset F of T.
No specified diagonal may be in F; no inter-component pair of B
may have a difference in F. Count F-translates of B: every B point
must be hit precisely twice by these translates (the two required
neighbors), and all outside points at most once. This leaves
48 shapes. For each, every unknown T point has its B translate
wholly in the remaining uncovered positions, and these new
translates must partition those positions exactly. Enumerate the
candidate points x≠0 with B+x contained in the uncovered set,
reject if insufficient count or if their union misses a position.
Only 21 marked shapes remain.

For each of the 21 exact-cover instances, branch on an uncovered
position with fewest compatible translates, deleting conflicting
translates after selecting one. At a complete cover, T consists
of F and the chosen points; independently check whether the
union of B and T internal nonzero difference sets is all511
vectors, as required for a 49-point ambient difference basis.
No candidate succeeds. Total 310,700 nodes, no node cap hit;
Python replay 6.91 seconds plus 8.31 seconds classification.

Reproducers:
- agent_signed_fourplanes_marked.py, generates
  agent-signed-fourplanes-marked-r9.json.
- agent_signed_fourplanes_cover.py (set data filename to
  agent-signed-fourplanes-marked-r9.json and cap 1000000; packaged
  marked version below).
- agent-signed-fourplanes-marked-r9-cover.log.

The exact-cover search verifies the signed cross equation by
construction: F handles B with multiplicity2 and some outside with
multiplicity1, and the other translates partition the remaining
outside positions. Both sides of the implication used are exact:
every hypothetical T extending F appears in this search, and a
reported solution would satisfy the full difference-basis condition.

Thus aperiodic B rank9 impossible in the signed branch. Combined
with the literature no-full-rank ordinary tiling result in
binary9-space and the required full affine rank of the ordinary
32-point factor (otherwise magnitude32 contradicts ambient Walsh
bound), the genuine tiling branch also excludes rank9.

## Extension to ranks 8 and 7

For affine rank r=8 or7, the relation code has dimension 15−r;
modulo the four mandatory plane-block rows it has k=11−r extra
rows (three or four, respectively). The same marked block orbit
classification works on k-tuples of local masks. Canonicalize
the four-block multiset under GL(k,2). For rank8 there are106
local types and168 global basis changes; for rank7 there are676
local types and20,160 global basis changes.

To avoid the 8.78 billion raw four-block multisets in rank7, use
lexicographic prefix augmentation: if a sorted four-type tuple
is lexicographically smallest in its GL orbit, then each sorted
prefix of length1,2,3 is also smallest in its orbit. Indeed a
transformation making a prefix strictly smaller produces a
transformed full tuple whose sorted prefix is at most that
transformed subtuple and hence strictly smaller than the
original full prefix. Thus generate only canonical prefixes.
Global even parity of each extra relation determines the parity
pattern needed from the last block. Check the completed
tuple under the full GL group. This preserves completeness.

C++ replay `agent_signed_fourplanes_general.cpp` on ranks8/7:
    rank  local types  canonical prefixes(1,2,3)  final candidates
      8      106             8,112,2048              14,897
      7      676             8,151,6718             197,404
    rank  valid shapes   forced-compatible   live root covers
      8       3,375             61                 20
      7      13,437             41                 25

Runtime 0.227s rank8, 36.35s rank7. The earlier non-prefix
rank8 independent loop checked 729,191 parity-feasible
multisets and produced exactly the same 3,375 shapes,61 forced
compatible,20 live cases.

Realize each shape B16 in its affine direction space U=F2^r.
The forced T generators belong to the root H/U layer in U.
Project the signed tiling to H/U (as in the low-rank proof):
the root T layer has 2^(r−4)+1 points, and every ordinary
nonzero quotient layer has 2^(r−4) points. Within the root
the signed equation is T0*B=1_U+B. Each ordinary layer is an
exact tile complement of B. Classify the root with the same
forced-generator/exact-cover logic as before, now inside U.

### Rank8 verification

Two U layers of T have sizes17,16. Enumerate all root17 signed
covers. Enumerate ordinary16 exact complements, normalizing one
ordinary point to0 by an independent U translation; this changes
neither internal difference coverage nor the cardinality of the
only cross-layer sumset. For every root and ordinary pair, require
    D(B) ∪ D(T0) ∪ D(T1) = U\{0},
    T0+T1 = U.
Both necessary and sufficient for internal H directions to
be covered. Every candidate fails. Across 20 cases:
24,946 root nodes, 9,944 signed root completions; 468,905 ordinary
nodes,96,408 normalized ordinary complement completions.
Complete replay12.79s, no caps hit.

### Rank7 verification

Four U layers have sizes9,8,8,8. Enumerate signed root9 covers,
and ordinary8 exact complements normalized up to translation.
Every distinct pair of ordinary layers must have sumset size≥56,
since each nonzero quotient shift combines one such pair
(capacity64) with a root+ordinary pair (capacity72) to cover U128.
Likewise every root+ordinary sumset must have cardinality≥64.
Thus form the compatibility graph on normalized ordinary tile
shapes (no duplicate shape possible, as its self-sum ≤29).
Only triangles in this graph can supply the three ordinary
layers. For each root cover, require all three root compatibility
conditions and complete U-internal difference coverage
D(B)∪D(T0)∪D(T1)∪D(T2)∪D(T3)=U\{0}.
If this passes one can test the remaining three opposite-pair
partitions by a single shared translation offset:
root positioned as enumerated, ordinary layers translated by
s1,s2,s3; the relative shift between their pair sumset and
the root+other layer sumset is the same d=s1+s2+s3 for all
three partitions. Enumerating all d∈U is exact.

In fact none reaches that final shift test: all 25 cases fail
internal coverage. Total 979 root nodes/384 signed root
completions,35,477 ordinary nodes/15,504 complements before
translation deduplication. Runtime20.526s.

Replays:
    g++ -O3 agent_signed_fourplanes_general.cpp -o /tmp/signed
    /tmp/signed 3   # from repository root, rank8
    /tmp/signed 4   # rank7
    python radius2/agent_signed_fourplanes_r8_cover.py
    python radius2/agent_signed_fourplanes_r7_cover.py
(compile source path radius2/agent_signed_fourplanes_general.cpp
when running from repository root).

Combined with the rank≤6 obstruction (agent-a49-16split-lowrank.md),
all signed cases are excluded. Consequently a 16/33 cut in any
hypothetical A49 must use the genuine ordinary tile branch:
0∈T, T'=T\{0} tiles B exactly, and B is aperiodic with affine
rank7 or8. No conclusion about those two ordinary-tile ranks yet.
