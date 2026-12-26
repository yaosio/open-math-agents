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
