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
