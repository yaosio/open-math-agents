# Difference lift and compatible Euler splice for arbitrary alphabet size

Rigorous sufficient construction and obstruction, not an existence result.
Independent of the five-letter private-helper/forced-core construction.

Let alphabet Σ = Z/k, n ≥ 3. For a cyclic word S define its cyclic first
difference D(S)_t = S_(t+1) − S_t mod k. A length-n word modulo global
translation is uniquely specified by its n−1 successive differences.

## 1. No single equivariant block construction

There is no de Bruijn word of order n ≥ 3 of the form

    W σ(W) ... σ^(m−1)(W)

where σ is a nontrivial alphabet permutation of order m and W has length
k^n/m.

Proof: uniqueness of each pure a^n window forces every alphabet cycle of σ
to have length m. Otherwise σ^r for some 0 < r < m fixes a pure a^n word,
which then occurs at two offsets r|W| apart in the cyclic word. Write each
letter as (i,j), i ∈ {1,...,q}, j ∈ Z/m, q=k/m, with σ increasing j.
Quotient de Bruijn vertices and arcs by σ, normalizing the first letter's
phase to zero. Each quotient arc (i1,0),(i2,j2),... has voltage j2 from
its normalized prefix to normalized suffix. A lifted walk accumulates these
voltages when advancing between successive length-(n−1) vertices.

The posited word traverses each quotient arc exactly once in one block.
The sum of all voltages is

    q² k^(n−2) Σ_{j=0}^{m−1} j  ≡ 0 mod m

since m divides k^(n−2) for n ≥ 3. The endpoint of a block therefore agrees
with its initial phase, contrary to the demanded phase shift by σ. QED.

For order n=2 the same sum is nonzero only for m even and q odd, and
equals m/2; it is a phase-one shift only for m=2, q odd. Thus even
at order two exact symmetry is highly restricted.

This obstruction concerns exact repeated blocks, not arbitrary de Bruijn
words or arbitrary circulations.

## 2. Difference lift yields k edge-disjoint closed cycles

Choose any cyclic k-letter de Bruijn word D of order n−1. Its length
L=k^(n−1), and each residue occurs k^(n−2) times. The sum of its letters
is 0 mod k, because n≥3. Integrate it:

    W_0 = 0 (or any chosen constant)
    W_(t+1) = W_t + D_t mod k.

This defines a cyclic W of length L. Its k translates W+j, j ∈ Z/k,
give edge-disjoint directed cycles in the order-n de Bruijn graph: together
they cover all length-n words exactly once. Indeed the difference pattern
of each length-n word occurs at a unique position in D, and at that position
exactly one translation gives its first letter.

Their ordinary contact graph (two cycles touch if they share a length-(n−1)
vertex) is connected automatically: the cycles partition the edges of the
strongly connected de Bruijn graph, and disjoint contact components would
partition all vertices into disconnected nonempty parts.

D contains a unique all-zero (n−1)-window. Anchor W at its corresponding
pure run and translate so that it is 0^n. In particular W itself is **not**
an ordinary de Bruijn word of order n−1: a pure n-run repeats its pure
(n−1)-window.

## 3. Additional balanced-lift and height-compatible contacts

Require W to contain every letter exactly k^(n−2) times. This condition is
extra; balanced D does not guarantee balanced integration. Then each of the
k cycles has zero net count vector modulo the all-ones vector, i.e. its
prefix count walk is closed in Z^k / Z·1.

For any proposed integer directed metric d on the labels satisfying

    0 ≤ d_ab ≤ n, d_ab + d_ba = n for a≠b, d_aa=0,

let the global count-difference box be
    -d_ab ≤ x_a − x_b ≤ n−d_ab,  for a≠b.
A width-n box bounds discrepancy by n over **every** cyclic interval,
since differences of any two prefix heights have absolute pairwise value
at most n.

For each translated cycle j, its pure-j^n run must start at the minimum
of all differences x_j−x_a: the next n emissions increase these by n.
Consequently the height offset at that position, in the quotient, is
uniquely dictated by the common box:

    h^j_j=0, h^j_a=d_ja.

Write c_a(t) for prefix counts along W from the start of its pure run.
Then the translated cycle j has height

    G_j(t)_a = d_ja + c_(a−j)(t)  (modulo the all-ones vector).

There are no additional unknown height offsets. The common-box feasibility
condition is exactly

    -d_ab ≤ d_ja−d_jb + c_(a−j)(t)−c_(b−j)(t) ≤ n−d_ab

for every a≠b, j, t. Compute min/max prefix count differences of W once;
this converts all t inequalities into two linear inequalities per (a,b,j).
The triangle constraints on d follow from these conditions at the pure-run
starts; they can also be checked explicitly.

Two cycles i,j have a *height-compatible contact* if positions t,u have
the same upcoming (n−1)-word after their translations, and G_i(t)=G_j(u)
in the count quotient (all k coordinates differ by the same constant).
This is an exact, independently checkable condition.

**Sufficient theorem.** If balanced W admits a common width-n box and its
height-compatible contact graph on the k translated cycles is connected,
then an order-n de Bruijn word of discrepancy n exists.

Proof: pick a spanning tree of compatible contacts. Interpret each cyclic
tour in the augmented graph on (length-(n−1) vertex, count-height quotient).
The contacts are literal common vertices in this graph. Splice tours
along the tree (equivalently, apply Euler's theorem to their union), which
preserves every edge exactly once and all the visited heights. Project to
the original de Bruijn graph to obtain a de Bruijn word. For each edge its
height increment is its emitted first letter's unit count vector in the
quotient, so the projected prefix heights really are count differences.
Every visited height is in the common box. Thus discrepancy is ≤n,
including wraparound because the whole word is balanced. A pure n-window
forces discrepancy ≥n. QED.

## 4. Implications and honest limitations

- It replaces a full k^n-step construction search with a difference Euler
  tour of k^(n−1) steps, common-box integer feasibility on k labels, and a
  spanning tree among just k cycles.
- A completed candidate is checkable in O(kL) or polynomial multiples of
  L, using hash maps keyed by the upcoming word and quotient height.
  The ordinary graph is connected automatically, so only height agreement
  can obstruct the final splice.
- For even n, centered width-n intervals are alphabet invariant (counts
  spread ≤n/2), and a base W that satisfies this condition after the
  specified offset makes every translate safe. This is a particularly
  simple sufficient subclass. It is not necessary.
- Exact translated-block repetition is impossible, but these closed
  translated cycles need not remain contiguous: splice defects are the
  point of the construction.
- No universal balanced integrated D or common-box feasibility theorem
  has been established. A difference sequence search can still be large.
  The approach is an alternative sufficient route, not a proof for k≥6.

## 5. Exact order-three positive control and restricted pilots

`agent_difference_lift.py` implements exact witness verification and
augmented-graph Euler splicing, followed by an independent check of every
length-three window and prefix-difference range. Its bounded DFS builds W
directly, assigning every cyclic ordered pair of differences once, keeping
all prefix heights in the chosen common box and all letter counts at most k.

For k=5, n=3 and cyclic tournament metric

    d_ab = 1 if b−a mod 5 ∈ {1,2}, otherwise 2 (a≠b),

the following length-25 base W was found after 8,182 visited DFS nodes
(about 0.037 seconds on the research machine):

    0001212423313044120321443

There are five height-compatible contacts, forming a cycle
0−2−4−1−3−0, and the resulting 125-letter Euler word has all 125 triples
exactly once and discrepancy exactly 3. The JSON artifact
`agent-difference-lift-5.json` stores W, d, contacts, and full witness.

Small bounded pilots on other alphabets, with fixed (cyclic where possible)
1/2 tournament boxes:

- k=3: the selected cyclic box exhausted seven DFS nodes, with no lift.
- k=6: a selected near-cyclic box (arbitrary antipodal orientation)
  exhausted 149,038 DFS nodes with no lift.
- k=7: three runs capped at two million nodes each found no complete
  balanced lift.
- k=8: two runs capped at 500,000 nodes each found none.

These are **not** negative results for the general conjecture, or even for
every metric in the lift construction. They motivate stronger structural
balance conditions before any larger search.

## 6. Necessary cyclic-average presolver

If W admits an integer common metric d for *all* translates, averaging d
under all simultaneous cyclic label shifts gives a cyclic rational metric
d̄ with denominator dividing k. All common-box inequalities are linear
and invariant under this permutation (since every translate was required),
so d̄ is also feasible. This is a necessary test, not a sufficient substitute
for the original integer metric and height-compatible contacts.

Write v[r] = k*d̄_(0,r). The finite possibilities satisfy v[0]=0,
v[r]+v[k−r]=nk, and cyclic triangle inequalities
v[(a+b) mod k]≤v[a]+v[b]. For even k, the antipode has distance n/2,
possibly fractional. The base-prefix integer height constraints reduce to

    ceil((v[b]−v[a]−v[(b−a) mod k])/k) ≤ c_a−c_b
        ≤ floor((nk+v[b]−v[a]−v[(b−a) mod k])/k).

Enumerate the height states reachable from zero, using a representative
with c_0=0. The pure-0 start forces every other coordinate into [-n,0],
so there are at most (n+1)^(k−1). Retain only those also able to return
to zero. Every balanced W is a closed walk in this SCC. For n=3, inspect
every three-step emission path, including paths through the zero height.
Each required difference pair must occur in at least one such triple.
Additionally it must be possible to assign each difference pair to an
allowed first emitted letter, with capacity k for each letter (the same
argument applies independently to the second and third letters). This
is a capacitated Hall matching condition with elementary exact augmenting
path verification.

The exact presolver `agent_difference_presolve.py` checked all 45 distinct
rounded cyclic-average boxes for k=6; four fail Hall matching, 41 survive,
about 0.19 seconds. All 25 boxes for k=5 survive. Simple cyclic k7 and
antipodal-average k8 boxes pass, with 211 and 204 reachable/co-reachable
height states respectively. Thus missing triples and Hall pruning do not
in themselves close larger cases.

For a tighter necessary model, form vertices (height, next two letters).
A triple (a,b,c) at height H is an arc from (H,a,b) to (H+e_a,b,c),
with the height updates taken in the count quotient. Retain exactly one
edge with each **difference pair** label ((b−a),(c−b)) and balance every
vertex. Connected selected support yields a balanced W in the relaxed
common box by Euler traversal. The actual integer metric and colored
contacts remain necessary checks. The k6 antipodal-average graph has just
58 height states, 390 augmented vertices and 1,062 arcs, with 36 required
labels; simple k7 has 211/2,394/8,442, k8 average 204/2,210/7,245.
The bounded discovery model is in `agent_difference_circulation.py`.

## 7. Prior literature and novelty scope

The underlying cyclic difference homomorphism and lifting/cross-joining
construction are **not new**. See Alhakim and Nouiehed,
[Stretching de Bruijn sequences (2017)](https://scholarworks.aub.edu.lb/items/c4bea9e0-88a5-4b50-acd4-20986cd86213),
which extends Lempel's graph homomorphism and joins inverse cycles;
and Nellore and Ward,
[Arbitrary-Length Analogs to de Bruijn Sequences (CPM 2022)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol223-cpm2022/LIPIcs.CPM.2022.9/LIPIcs.CPM.2022.9.pdf).
The candidate contribution here is specializing that established lift to
minimum discrepancy: balanced integration, pure-run-forced common-box
offsets, exact count-height contacts, cyclic metric averaging, and the
finite SCC/Hall and difference-label circulation presolvers. Novelty of
these discrepancy-specific refinements has not been established by a
comprehensive literature review.

## 8. Exact LP cuts and bounded integer pilot for k=6

The balance-and-label circulation relaxation has equations A x=b, x≥0.
A dual vector Y with integer coefficients satisfying

    Y_s − Y_t + Y_label ≥ 0   for every allowed arc (s,t,label),
    Σ_label Y_label < 0

is an exact infeasibility witness by summing the inequalities. The floating
LP solver only discovers approximate witnesses; multiply/round the dual
and raise all label coefficients by the maximum exact negative slack,
then require the label sum to remain strictly negative. The verifier uses
only integer arithmetic and regenerates every arc and every rounded metric.

The full k6 sweep certified 22 of 45 rounded averaged boxes infeasible.
Requiring the unique all-zero difference pair to occur exactly at the
anchored pure-0 triple (height zero, upcoming pair 00) certifies 24 of 45.
Both sweeps took about three seconds each. Exact replay:

    python agent_difference_lp_audit.py replay agent-difference-lp-audit-6.json
    python agent_difference_lp_audit.py replay agent-difference-lp-audit-6-anchor.json

The remaining 21 averaged boxes reduce to 11 representatives under
alphabet inversion a↦−a: W, difference labels and metrics invert together.
A small integer-flow pilot with two seconds per representative (including
conditional subtour cuts if required) reported infeasible for two boxes
and timed out for nine, finding no selected circulation. The two floating
solver negatives do not have machine-checkable proof logs and must not be
counted as rigorous exclusions. No candidate reached the connectivity
stage. Files `agent_difference_integer_pilot.py` and
`agent-difference-integer-pilot-6.json` preserve the exact scope and outcomes.

The remaining approach is mathematically plausible but not yet established
for k≥6. It is not a full obstruction to optimal discrepancy, even if all
45 boxes of this particular balanced difference-lift class are excluded.

## 9. Successful connected-walk construction for k=6,7,8

The parent independently replaced disconnected circulation search with
a direct label-unique connected walk in the augmented height graph.
A forward/backward reachability corridor removes all edges carrying
consumed labels and checks that every unused label remains available
on a path to the anchored final vertex.

The initial k6 breakthrough (`difference-reach-6-witness.json`) was
independently replayed: 36-letter W, integer common metric, connected
splice, all 216 triples and discrepancy exactly three.

For k7 and k8, `agent_difference_reach8.cpp` uses exact pair keys
(64-bit mask, full vertex ID); at k8 the complete label mask is all
64 bits, not an overflowing shift. Fixed seed random branch ordering
and local lookahead reject a step if its target has no unused outgoing
label (unless finished).

- k7: rounded cyclic-average vector [0,9,8,10,11,13,12], 144 height
  states, 4,379 arcs. Direct walk search seed97 found W after 2,440,912
  nodes in 0.10958 seconds; independently checked integer metric and
  connected splice yield all 343 triples, discrepancy three.
- k8: rounded vector [0,10,12,10,12,14,12,14], 512 height states,
  31,603 arcs. A one-sided candidate found after 2.865M nodes had no
  contact-compatible integer metric in the later solver pilot; this
  failure is not an exact negative. A bidirectional walk search with
  seed11 found a different W after **565,146 nodes in 0.0462 seconds**.
  Its joint metric/contact solve succeeded in 0.0412 seconds, followed
  by exact verification of all 512 triples and discrepancy three.

Bidirectional search starts with the forced pure-0 label and an empty
suffix at the root. It extends whichever endpoint has fewer available
unused-label arcs (ties forward). Any completion can be decomposed at
its chosen next endpoint; therefore this change of branch order is sound.
The prefix and reversed suffix concatenate only when all labels are used
and their endpoints coincide. A branch with no continuation at either end
is impossible, as long as unused labels remain. This eliminates the cost
of deferring all final-closure constraints until the end.

### Contact metric presolver

For potentially contacting translate i at base position t and j at u,
equal upcoming length-(n−1) context is necessary. Equality of quotient
heights at coordinates i,j, together with complementary distances,
forces the *metric-independent* condition

    P_t[0]−P_t[j−i]−P_u[i−j]+P_u[0] = n.

This alone also yields a necessary gcd test for the set of available
translation shifts in a candidate W. More strongly, for any third label a,
equal heights fix the triangle slack

    T = d_ia−d_ja+d_ji
      = P_u[a−j]−P_u[i−j]−P_t[a−i]+P_t[0].

The six permutations of (i,j,a) give either T or n−T, each already
bounded by the common-box inequalities from prefix extrema. Reject
a candidate contact if any of these six interval constraints fails.
This is an exact presolver implemented in `agent_contact_metric_fast.py`.
For the first k8 candidate it shrank 1,576 loose possible contact variables
to 32, allowing a much faster (uncertified) integer infeasibility report.
For the successful k8 candidate only 80 variables remained.

Saved exact witness files `agent-difference-reach-7-witness.json` and
`agent-difference-reach-8-witness.json`. The positive results cover order
three for these alphabet sizes only, not infinite orders or arbitrary k.
