# Full diameter-two clique relaxation and 25-word forbidden cores

For a code of size 100 with minimum distance 3, any diameter-two
anticode has at most one chosen word. Every diameter-two clique in
any Hamming space is contained in one of three patterns: radius-one
ball, two-coordinate plane, or four-point binary parity tetrahedron.
Normalize a member to 0. All other supports have size at most two.
Distinct two-supports intersect, and their symbols agree on the
shared singleton. An intersecting family of 2-subsets is a star or
triangle. One support is contained in a plane; a star with at least
two edges has a common nonzero symbol and all possible singletons
at its center, so lies in a ball. A triangle forces three exact
weight-two words, no weight-one word, and gives the tetrahedron.
With no weight-two words use ball at 0. For n=1 use the ball only.
This elementary classification and concrete generator were independently
audited. General optimal anticode reference: Ahlswede and Khachatrian,
"The Diametric Theorem in Hamming Spaces—Optimal Anticodes" (1998/99),
the theorem here is
self-contained and does not rely on it.

For ternary n=7 the new tetra types number 35*27*81*2=153090.
Only fully allowed ones are needed in a restricted conditional LP,
since any subset of <=3 tetra vertices lies inside some ball.
Six distinct broad-corpus near100 seeds were greedily shrunk to
28/26/28/28/28/27-word universally forbidden cores by this full
clique dual, versus 28/27/28/28/28/28 with ball+plane only.
Odd-cycle rank cuts were tested on two and did not shrink further.
Any nonnegative exact integer-weighted rank dual of cost<100*scale
certifies exclusion when every available vertex is covered>=scale.

A smaller set Q with a dropped word need not itself have LP bound
below 100. However the old dual implies that any 100-code containing
Q must choose at least one newly available deficient word. If every
one of those children Q+v has exact dual exclusion, Q itself is
excluded (branch proof). Additionally, each verified child excludes
v under Q, so its absence can be reused in later child LPs. In a
sequential chain the exact exclusion list E must equal precisely the
earlier proved absences. When the parent LP with E drops below100,
Q is forbidden. No reliance on numerical LP status: every rank
row, weight, cost and point coverage checked directly in integers.

Both independent routes found 25-word compatible forbidden patterns
(two different deletions of the 26-core); also verified 26 and27
cores in each route. Sequential chain for 25 uses19 proved absences,
final exact bound99.898528. Direct branch 25 has22 verified children.
These global clauses apply to every Hamming-isometric image, no
assumptions about a parent99 or symmetry type. They are restrictions
only, not a proof that a 100-code cannot exist.

Independent verifier verifies every explicit row (diameter or odd
cycle cap), exact deficit list, cost, selected support, empty
exclusions for unconditional direct/branch leaves, and each chain's
prior exclusions. Full logs and generator sources included. The
25-only compact certificate files give both new strongest cores; the
remaining 26/27 records are archived separately, reconstructible with given script
and exact seeds. All results are ordinary exact certificates, not
Lean proofs or accepted LTS solutions.

Reproduce: gunzip certificate files, then python
verify_global_explicit_rank_duals.py <json files>. Seed word lists
are in global-corpus100-six-phase-seeds.json. To regenerate, extract
each list to a space-delimited text file and run the corresponding
LP script. LP search is heuristic but the certificates are exact.
