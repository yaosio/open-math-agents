# Stationary token layers in the constant-interior uniform metric

Let k≥2 and S≥1. Call an integer cyclic vector y=(y_0,...,y_(k−1))
with total S legal if every nonempty proper cyclic interval has sum
in [−1,S+1]. This is the constant-interior c=1 token representation
of discrepancy n=S+2. A letter a is emitted by transferring one unit
from position a−1 to a; the resulting vector must also be legal.

## 1. Deletion lemma for arbitrary S≥2

Call a proper interval low if its sum equals −1. A position i is
deletable iff it lies in no low interval, and then y−e_i is legal
of total S−1. Indeed any interval containing i had sum at least zero
and retains sum ≥−1 after deletion. Every high interval of sum S+1
is the complement of a low interval, so contains i and loses one.
All other upper bounds are automatic. Conversely deleting within a
low interval violates the lower bound.

The family of low intervals has pairwise disjoint inclusion-maximal
members. For two intersecting low intervals with proper union,
cutting outside the union makes them ordinary linear intervals;
their nonempty intersection and union are proper intervals whose
sums are both ≥−1 and add to −2, hence both are low. If their union
were the full circle, the intersection would have sum −S−2.
But the intersection comprises at most two proper cyclic intervals
and therefore has sum at least −2, impossible since S>0.
Thus overlapping maximal low intervals are impossible.

If all positions belonged to low intervals, their maximal disjoint
members would partition the circle and its total would be negative.
This contradicts S>0. Hence a deletable position exists. Induct to
obtain an exact decomposition

   y = z + u,

where z has total 1 and proper cyclic sums in [−1,2], while u is
a nonnegative integer token vector of total S−1. Conversely every
such sum is legal by adding interval inequalities. This proves the
state-space cover for arbitrary S≥1.

## 2. Stationary-token cover for every legal edge

Let y' = y−e_(a−1)+e_a be legal. The deletable-position sets of y
and y' always intersect.

To see this, classify low intervals of either vector as common,
old-only, or new-only. An old-only low interval has sum −1 in y
and zero in y'; it must contain a but not a−1, thus starts at a.
A new-only low interval has sum zero in y and −1 in y'; it must
contain a−1 but not a, thus ends immediately before a.
Cut the circle at the boundary between these positions. Old-only
intervals are prefixes of this linear order and new-only intervals
are suffixes. If an old-only and new-only interval intersect, their
union is the full circle. In y their intersection would have sum
−S−1≤−2; for S≥2 this contradicts the lower bound even if the
intersection is counted as two proper cyclic intervals. 
In fact after the cut it is one contiguous interval, so the
contradiction also holds for S=1.

Now consider the inclusion-maximal members of the union of the two
low-interval families. Two maximal intervals of the same family
cannot intersect, by Section 1. If one is common, both belong to
the other one's family, so again they cannot intersect. The only
remaining case is old-only vs new-only, just excluded. Thus the
maximal intervals in the union are pairwise disjoint. Their sums
in y are −1 (old-only or common) or zero (new-only). They cannot
cover the circle of positive total S. A position outside their
union is deletable in both states.

Delete that *same* token in both y and y'. The two resulting
legal vectors of total S−1 still differ by emission a. Applying
the edge lemma inductively yields

   y = z + u,  y' = z' + u,

where z→z' is a legal emission-a edge in the total-one graph and u
is stationary nonnegative total S−1. Conversely adding a stationary
nonnegative u to any legal total-one edge gives a legal S edge.

Therefore the entire S height graph is exactly the union of
translated total-one height-graph layers indexed by nonnegative
integer vectors u of sum S−1. Vertices with identical physical
y=z+u are identified; coincident labeled edges are identified.
There are binomial(k+S−2,S−1) candidate layers. This is a graph
quotient, not an assertion that the layers are disjoint or that a
single layer contains a full higher-order path.

## 3. What a label-preserving path lift requires

One may follow individual legal core edges z→z' with u stationary,
then at a shared physical vertex y change representation
(z,u)→(z_new,u_new) with z+u=z_new+u_new. Such reallocation is a
zero-emission identification step, not a symbol in the eventual
word. Every legal finite or cyclic height path has such a
representation by choosing an admissible stationary layer for
each edge independently and switching at common vertices.
Conversely every represented path emits a legal full height walk.

For the order-n difference-lift problem, attach the physical
rolling context of n−1 emitted symbols to y (equivalently n−2
consecutive differences plus the physical first symbol). Keep
this context unchanged at zero-emission reallocation steps.
The next actual emission updates the context and contributes
one difference label of length n−1. Quotient contacts must
compare the **full** y and context under cyclic rotation, not just
the core z or its shorter context. The torus/phase voltage is
likewise a physical attribute of the emitted path.

This recovers the exact general height graph, but does not give
higher-order label-cover existence from lower-order existence.
In particular one fixed low-order edge walk plus a moving token
is a much stronger restricted subclass.

### Explicit counterexample to automatic physical-token tracking

For k≥5, S=2, start at the pure-root vector
(-1,0,...,0,3). A legal emission prefix is 00002133213.
Its order-four difference labels for the complete length-four
windows are all distinct. At each state track the positions i of
an extra physical token reachable from the initial decomposition;
a move may either leave i stationary or carry it forward from
a−1 to a, provided the before/after deleted core vectors are both
legal. After 0000 only i=0 is reachable. After emissions
2,1,3,3,2,1 the reachable sets are respectively
{0},{0,1},{0,1},{0},{0},{0,1}. The last 3 forces the unique
deletable position {3}, so no tracked extra token remains.
Thus freely switching representations at shared full-state
vertices is strictly more general than literal forward token
motion; the stationary-edge theorem does not silently justify
one fixed tracked-token path.

## 4. Structured shuffle test (restricted subclass)

Given a fixed total-one order-three base word B of length k^2,
interleave p complete repetitions of B with a single extra
token moving cyclically, emitting 0,1,...,k−1 periodically.
The resulting length k^3 word has balanced counts and fits the
constant-interior n4 box. To avoid repeated B-only length-four
windows, at most one of p repeated occurrences of a given base
start can stay uninterrupted; each extra emission breaks at most
three such base windows. Therefore p≤floor((3k+1)/4).
The unique label 111 permits at most one four-token-only run,
all other token-only runs length ≤3; hence p≥ceil(k/4).

Instead of enumerating shuffles, construct the periodic torus
on (i mod k^2,j mod k,last-three source-choice bits). Each arc
emits B_i or token j, advances the relevant index, and is labeled
by the difference triple of the three remembered and one new
physical letters. The four possible pure-root placements of
one token among three pure B zeroes are the only arcs allowed
to emit label 000. A balanced connected integral circulation
using every label once, with compatible rotation contact,
would give a genuine higher-order witness. The model is smaller
than unrestricted order-four graph but much more restrictive.

agent_token_shuffle_graph.py implements this reduction. Bounded
MILP reported infeasible on three k6 bases and one k7 base,
including suffix-family-6/7-witness.json. Even relaxed integral
circulation (without contact and connectivity or B-count bounds)
reported infeasible for the suffix-family 6/7 bases, while its
continuous relaxation is feasible. These numerical solver results
are not general mathematical impossibility claims.

## 5. Polynomial stationary-layer test for an entire path segment

For a given sequence of legal vectors y^(0),...,y^(L) of total S,
one fixed stationary u works throughout exactly when u is a
nonnegative integer vector of total S−1 and, for every proper
cyclic interval I,

  max_t y^t(I) − 2 <= u(I) <= min_t y^t(I) + 1.

Necessity and sufficiency follow simply by testing all interval
bounds of each y^t−u. Thus a stationary-layer test requires no
enumeration of the binomially many possible u. Compute the
interval extrema, encode u via prefixes U_0,...,U_k with
U_k−U_0=S−1, and impose nonnegative increments U_(i+1)−U_i≥0.
Each nonwrapping interval sum is U_j−U_i; a wrapping interval
is obtained using its complementary nonwrapping sum and S−1.
All resulting inequalities are difference constraints with
integer constants. Feasibility is equivalent to absence of a
negative cycle in their constraint graph, and any shortest-path
potential solution gives integer prefixes (fix their common
translation arbitrarily). This is polynomial time in k,S-bit-size
and segment length, using O(k^2) constraints.

For S=2 this specializes to intersecting all deletable-position
sets. Feasibility is hereditary under deleting ends of a segment.
Consequently for a fixed path, greedily take the longest feasible
prefix segment, switch at its end, and continue. This minimizes
the number of stationary-layer segments: any optimal first
segment ends no later; trim its subsequent segments to begin at
the greedy endpoint, preserving their feasibility and not
increasing their number. Apply induction to the remaining suffix.
Junctions share the physical endpoint vector and retain the
rolling context exactly. This supplies a precise path-complexity
measure for constructive higher-order candidates, independent of
any claim that these candidates exist.

A Boolean SAT encoding of the fixed-base relaxed k6 suffix-family
shuffle circulation (one edge per triple label, equal incoming and
outgoing Boolean counts at every vertex) had 3456 variables and
114624 clauses. Z3 reported UNSAT in 9.218 seconds, but its DRAT
log did not pass the external checker even after exactly verified
input renumbering. Disabling preprocessing yielded a 45-second
timeout. Neither result is asserted as a certified negative.
The generator and solver scripts are retained; the large failed
proof logs are intentionally not archived.
