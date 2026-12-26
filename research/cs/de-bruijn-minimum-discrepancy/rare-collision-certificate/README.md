# Rare-head matching: all-order sparse collision certificate (five letters)

**Ordinary exact finite-pattern certificate, not yet Lean verified.**
There is an all-order bound of ten nonzero twisted differences on any forced
orbit whose rare-head helper, obtained from a mean-one normalized integer lift,
is also obtainable from a different such forced orbit. This is not an
exhaustive search over word lengths. It is a fixed finite audit over
alphabet-size-five support and order patterns, with a short proof that every
length is covered. The previous verified dense-helper theorem supplies the
existence part. Global tour assembly and the sparse exceptions remain open.

Definitions: F rotates a word left and increments the moved letter modulo
five. A word is free iff every missing symbol a has a witness, namely a-1
occurring before a+1. A nonfree/forced orbit has some ternary representative
with letters 0,1,2, up to common translation. A normalized integer lift is
obtained by applying a suitable number of *integer* F rotations, then a
common integer translation to make the mean one. Its values lie in one of
[-1,2], [0,3]; all occurrences of the low extreme precede all occurrences
of the high extreme, and at most one adjacent internal pair differs by more
than 2 (the seam between the original tail and incremented prefix). These
facts follow directly from the rotation; the preceding Lean theorem
ForcedChecksumReduction.dense_forced_has_helper proves a normalized lift
exists and a free head edit exists when the orbit has >6 nonzero twisted
differences.

For a tail, call a letter bad if it is absent and has no witness in the tail.
The tail is not free whenever adding the original head gives a nonfree word.
A new head b repairs exactly bad b and bad b+1 (the latter only when b+2
is present). Thus whenever a repair exists, a repair absent from the tail
exists: if the original repairing head is present in the tail, the only
bad letter is its successor, and adding that bad letter itself works. More
generally if a repairing head b is absent, it must itself be bad: otherwise
the only bad letter is b+1, which is absent, making a witness for b impossible.
The rare repairing head is unique for a fixed tail: one bad letter must be
the rare head; with two bad letters they must be consecutive and the
predecessor is uniquely selected. These arguments use five distinct cyclic
letters.

## Exhaustive structural audit
Assume two rare edits yield the same free orbit. Let the first edited word
be (b,P,c,Q), where the second cut occurs at c. The second edited word is
(c+q,Q+q,b+1+q,P+1+q), modulo five. The unedited source words are
(A,P,c,Q) and (B,Q+q,b+1+q,P+1+q); A,B denote integer heads and the rest
have the unique integer lifts in the designated intervals. For rare repairs,
b is absent in P,c,Q; c is absent from Q and b+1,P+1. Hence b!=c,
b+1!=c, P avoids b,c-1 and Q avoids b,c. Also both edited words are free,
both original words are not, and both rare heads are bad in their tails.

For every choice of b,c,q, the two intervals and integer heads, take each
possible distinct-letter support for P,Q. Both means are exactly one.
If type (segment,z) is a particular letter in P or Q, its multiplicity
contributes the 2-vector (integer lift in first source -1, integer lift in
second source -1). The two required sums are constants
(2-A-lift(c), 2-B-lift(b+1+q)). Each type in the support occurs at least once.
The remaining counts are nonnegative. A necessary condition is that the
remaining target lies in the cone of the vectors. In the plane this is
tested *exactly* by zero/single rays and pairs of noncollinear rays with
nonnegative determinant coefficients (conic Caratheodory). A type cannot
have an unbounded count unless the negative of its vector is in the cone
of the other vectors. For the bounded types the script finds a separating
integer dual u: u dot v >=0 for all types and strictly positive for every
bounded type. Taking the minimum positive value yields a rigorous bound
on their total count. The script asserts a dual was found, and no numerical
LP tolerance is involved.

For each support enumerate the three possible precedence possibilities for
every pair of distinct letters (only one direction or both). The resulting
relations are necessary summaries of actual words. Impossible pair
relations are filtered by a first/last-position DAG: the presence of
a-before-b imposes first(a)<last(b); absence imposes last(b)<first(a).
For a singleton occurrence use a duplicated adjacent formal occurrence,
which changes no distinct-letter precedence. The resulting DAG must be
acyclic. This consistency test is important: ignoring it leaves 144
spurious cyclic configurations. Concatenation and shifting determine all
full-word witnesses, nonfree/free conditions, and extreme order.

For each surviving configuration, consider transitions between different
unbounded letters in each segment. An edge must be allowed by precedence
and have integer difference <=2 in both sources. At most two exceptional
edges exist across the two segments (at most one per source). The audit
finds *no directed cycle* in any of these graphs. If B0 is the exact dual
bound on the sum of bounded occurrences, there are at most B0+4 remaining
pieces after deleting bounded positions and breaking the exceptional edges.
Each piece follows an acyclic graph, ignoring equal-letter repetitions.
Thus the number of changes is bounded by
2*B0+2+5+(B0+4)*max(0,L-1),
where L is the largest number of vertices on an unbounded path. The 5
overcounts all segment boundaries and the special twisted wrap edge.
The maximum preliminary bound among all 940 surviving cases is 25.

Finally enumerate only the run patterns, not the underlying words. Every
run contributes at least one occurrence of its letter. A partial run
pattern is rejected if the remaining mean target cannot be in the cone
or its ordered pairs contradict the declared precedence. At termination
all required precedences must hold; the original two source words (with
runs contracted) must have at most one internal exceptional edge each.
An existing actual word is never rejected by these necessary conditions.
Since total runs in P,Q <= preliminary-change-bound+2, this finite DFS
covers every word length. It visits just 7475 nodes. The twisted nonzero
count is independent of run lengths; the maximum is **10**. For coincident
cuts with q!=0, the same two-mean/precedence support audit finds zero
possible configurations. For q=0, the equal tail and mean force the
same head, i.e. the same source, not a collision.

The exact audit is executable as python3 rare_collision.py and asserts
the three decisive results: no unbounded transition cycle, maximum ten
nonzero twisted differences, and no distinct same-cut source. Independent
direct enumeration of ternary words, without the cone or run analysis,
agrees for orders 6 through 12. See verify_rare_instances.py and logs.

## Consequence
For order N, every dense forced orbit (>10 nonzero entries) has a rare
helper (by the previous >6 theorem and the simple rare-head argument).
No two distinct forced orbits can share any such helper if either is
dense. Choose one arbitrarily for each dense orbit: this gives an
injective assignment, and those helpers cannot interfere with the same
rare-head assignment on sparse orbits. All missing rare repairs and
all rare-repair matching conflicts therefore live in at most
sum(j=0..10) binomial(N,j)*4^j twisted-difference sequences, before
quotienting by rotations and sum/validity checks. This is polynomial
rather than exponential in N. It does not give a practical small bound
for moderate N, nor yet solve the sparse family or the distinct-label
global connectivity requirements of the original de Bruijn construction.

## Stronger result: cubic rather than degree ten

The 1312 possible collision run patterns can be enumerated with exact
rational row reduction (rare_collision_parametric.py). For each pattern
the lengths of bounded-type runs have a fixed total bound, <=16; fixing
these requires a constant number of choices independent of N. The other
run lengths satisfy three linear equations: sum of lengths = N-2 and the
two means. If there are m unbounded run lengths and the corresponding
three-row coefficient matrix has rank r, at most m-r lengths are free
variables, each in [1,N]. The finite pattern audit establishes m-r <=3
for every case (1002 patterns dimension zero, 256 dimension one, 48
dimension two, 6 dimension three). Therefore there are only O(N^3)
collision pairs, not merely O(N^10) sparse necklaces. The rank computation
uses exact fractions, not floating-point linear algebra.

The resulting generator (generate_rare_collisions.py) solves those three
equations over the integers for each pattern, pivoting on unbounded
columns first. It independently checks both means, free/nonfree status,
and common helper orbit, and deduplicates by actual twisted necklaces.
It returns exactly the same collision counts as direct ternary
enumeration for orders 7-12. It generates all collision candidates at
order 30 in 6.3 seconds: 11159 distinct helper keys, 22318 source keys.
Direct ternary enumeration would have required 3^30 =
205891132094649 words before orbit quotienting. The finite pattern
audit and generator use only exact arithmetic. Runtime includes generation
and deduplication, not an estimate of the original conjecture's full
solution time.

The no-head exceptional family also admits a sharper O(N^2)
enumeration. By the previously Lean-checked four/five-run theorem the
tail either has <=3 runs or uses a pair of adjacent letters. With at
most three runs, two equations (tail length and tail sum) determine
two distinct-letter runs, so at most one length is free. With an
adjacent pair including mean one, at most two positions differ from
one, so choose their locations; if the pair excludes one then
the tail has length <=2. generate_nohead.py implements this split,
tests all actual head edits, and checks the normalized order. It
generates the exact direct-census no-head counts for orders 6-12;
order 100 has 5294 candidate keys in 0.97 seconds.

Combining them, for five symbols the **entire exceptional matching
family can be generated from a fixed catalogue with O(N^3) candidates**,
whereas before even identifying those exceptions required traversing
O(3^N) forced types. Dense forced sources possess private free helpers.
The generator may conservatively include sources having an alternative
repair. This statement concerns the matching stage only; proving all
exceptional and dense attachments admit safe buffer labels and form
one connected terminal cycle remains a separate problem.

Reproduce:
  python3 rare_collision_parametric.py
  python3 generate_rare_collisions.py 7 8 9 10 11 12 20 30
  python3 generate_nohead.py 6 7 8 9 10 11 12 20 30 50 100
The parametric script emits the pattern JSON, so no large input files
are needed. The O(N^3) count refers to candidate run-length assignments;
the implementation's time additionally includes word construction and
canonical necklace computations.

## Exact sparse matching experiment, with complete reservation protection

The first sparse matching experiment reserved only potential rare helpers of
sources with >10 nonzero entries. This is insufficient to protect private
helpers of nonexceptional sources with smaller support; it is retained as
an intermediate experiment, not a global matching result. The repaired
matching test match_sparse_all_private.py reserves a potential helper if
*any* normalized source outside the cubic exception set can obtain it
as a rare-head repair. To test reservation, rotate and translate the
candidate helper, require its head absent from its tail, lift the tail
to either integer interval, solve uniquely for the original head by the
mean equation, and require the actual nonfree/extreme-order conditions.
The inverse test agrees exactly with forward direct enumeration on
all candidates at N=8,10,12 (verify_private_reservations.py).

All remaining exception sources may use any free one-head edit at any
phase; greedily consume private helpers, then perform exact maximum
matching. For N=20 (3^20=3,486,784,401 ternary representatives before
quotienting), just 6312 exceptional candidates are generated. Of these
6298 have an unreserved free neighbor and *every one* is matched by
private-helper peeling alone. 14 remain, all with <=3 nonzero differences.
Observed unmatched count is floor(N/2)+4 at N=8,12,15,20: two-block
(2,2) necklaces, pure (4), and three fixed near-pure (4,1,4) patterns.
The cubic generator plus complete reservation matcher took 16.45s at
N20. This is finite exact evidence, not a proof of that linear residual
classification for all N.

Expanding only around sources whose free helpers are all reserved releases
exactly two additional sources at N8,12,15, no further expansions.
This does not eliminate the two deficiencies: it isolates two disjoint
two-source/one-helper Hall components. At N12:
  000000004014 / 000000004104 -> 000000004334
  000000041004 / 000000041414 -> 000000041234
The same suffixes appear at N15. Such configurations suggest including
a small non-star core or routing those two pairs through forced
neighbors, rather than repeatedly reassigning the same helpers.
Remaining global connectivity and buffer labels are unresolved.

The candidate generator with Booth linear-time necklace canonicalization
(generate_rare_collisions_linear.py) agrees with the original direct
rotation routine. N50 gives 55,619 shared helpers and 111,238 source keys
in 35.3 seconds, without enumerating any of the 3^50 ternary strings.
The isolated candidate stage is not the full de Bruijn verification.

### Ordinary proof that the observed no-free-neighbor core is unavoidable

The pure orbit (delta skeleton 4) has no one-edit free neighbor: in its
constant representative a single edit yields at most two symbols, hence
the alphabet of size five has an adjacent missing pair. For skeleton
2,2 the existing Lean theorem ForcedFiveNeighbors.edited_blocks applies:
a suitable representative is a two-block word 0^u 3^v and every
one-coordinate modification is forced in either that phase or its
block-shift phase. For the specific necklace 0^(N-3)414 (N>=3), rotate
the differences to 4,1,4,0,...,0; its representative is
(0,4,0,...,0). Any one-edit neighbor orbit can be represented by editing
one coordinate of this representative, because moving the edit
backwards through the register merely rotates the coordinate and
possibly subtracts its increment. If the unique 4 is edited, the
new word has at most two letters. Otherwise its support is contained in
{0,4,c}. If c is anything but 2, a consecutive missing pair remains
(or at most two symbols are present). For c=2, freeness requires the
missing-letter witnesses 0 before 2 (for missing 1) and 2 before 4
(for missing 3). But the unique 4 is at position 1, so the only possible
2 preceding it is at position 0, which has no preceding 0. Hence this
orbit too has no free one-edit neighbor in any phase. Thus these
floor(N/2)+2 specific necklace classes really must be handled via a
non-leaf core or multi-step forced paths; this is not merely an observed
matching failure. It is still unproved that no other no-neighbor
families exist at higher orders.
