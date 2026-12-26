# Support eight is impossible in a four-dimensional quotient

Combined with the six- and seven-support obstructions, this shows any
50-point difference basis in F₂¹⁰ must meet at least NINE cosets in
every six-dimensional kernel. This is an ordinary mathematical reduction
and exact finite certificate, not a Lean proof or global upper bound.

## 1. Use the exact occupancy classification

Parent's quotient-8-canonical-profiles.json gives one viable canonical
quotient support, {0,1,2,3,4,5,8,10}, with two size profiles up to
affine symmetry. Fibers at 0 and 3 are singletons, at 4,5,8,10 have
size eight, and at 1,2 either sizes 8,8 or 7,9. Base5 agent's exact
convolution argument excludes 7,9: their 63 pair sums must all be
distinct and miss one of the 64 kernel vectors, because the double
singleton/singleton representation can add at most one. Fourier
coefficients of their convolution at all nontrivial characters have
magnitude1. Both factors have integer coefficients, so each factor
has magnitude1 at every nontrivial character. Parseval for the size7
factor would require 7²+63=64*7, false.

Write A,B,C,D,E,F for the size8 fibers at 1,2,4,5,8,10 respectively.
All fibers are viewed after subtracting quotient representatives; the
two singleton fibers are denoted L₀,L₃.

The 15 quotient pair classes, from direct XOR of labels, are:

    q=1:  L0+A, B+L3, C+D
    q=2:  L0+B, A+L3, E+F
    q=3:  L0+L3, A+B
    q=4:  L0+C, A+D
    q=5:  L0+D, A+C
    q=6:  B+C, L3+D
    q=7:  B+D, L3+C
    q=8:  L0+E, B+F
    q=9:  A+E, L3+F
    q=10: L0+F, B+E
    q=11: A+F, L3+E
    q=12: C+E
    q=13: D+E
    q=14: C+F
    q=15: D+F

Therefore C,D and E,F form opposite sides of an exact K₂,₂ tiling
constraint; their same-side sums C+D and E+F must have size ≥48.
Every A/B to C/D/E/F pair has sum-size ≥56.
A+B must be exact: if not, with 64 representations and at least
63 covered values, it has exactly one duplicated value and one
missing value. There is a character distinguishing them, for which
the convolution Fourier coefficient is ±2. Both factors have even
cardinality and thus even coefficients, so their product cannot be
±2. Contradiction.

## 2. Four K₂,₂ fibers must have XOR zero

Base5's Walsh-period lemma: if X+Y tiles the binary kernel exactly
and |X| divisible by4, XOR(X) is a period of Y (see seven-support note).
If any of C,D,E,F has nonzero XOR p, both opposite-side factors have
common period p. Their mutual sum covers at most
2*(8/2)^2=32, smaller than the required48. Thus all four have XOR zero.

## 3. No linear high fiber

First, every high size8 affine-linear fiber U tiles with ALL other
high fibers. Translate U to a 3-dimensional subspace. Such sums are
unions of whole U-cosets of size8.

If U=A or B, its pairs with each of the four K₂,₂ fibers are
compensated by a singleton translate of the other same-side member.
Both such pair-sums have size≥56, so each partner occupies at
least seven U-cosets and hence has at most two points in any
U-coset. Its singleton translate cannot cover a missing whole
8-coset of the other sum. Both sums must therefore be full. The
remaining exact pair A+B is already known.

If U belongs to C,D,E,F, then its pairs with A or B are compensated
by singleton translates of its same-side member V. Since U+V
must cover≥48, V occupies≥6 U-cosets and has at most three points
in any. Its singleton translate cannot fill a missing whole coset
of U+A or U+B. Both must therefore be full. Now U+V, if it misses a
whole coset, must have it covered by two singleton translates of
A and B. But A and B each have one point per U-coset (their sum with
U is full and their size8). Thus at most two points of that coset
can be filled. Contradiction. Across the K₂,₂ already exact.

If at least three high fibers are linear, normalize them to axes
and diagonal; all remaining high eight-sets are transversal
permutation graphs meeting their translates, so the exact
48 complete-mapping classification in the six-fiber proof forces
them linear too. Their internal differences cover at most42 nonzero
vectors, and singleton fibers contribute none to the zero quotient
coset. Impossible.

If exactly two are linear, normalize them to horizontal and
vertical axes. Every other high fiber is a nonlinear permutation
graph. Our 756-class enumeration in the six-fiber proof showed no
two nonlinear permutation graphs tile complementarily. However,
the graph of known exact pairs is the disjoint union of an edge AB
and K₂,₂. Its minimum vertex cover has size3, so deleting two
linear vertices leaves at least one edge between nonlinear fibers.
Contradiction.

If exactly one is linear, normalize to vertical U. Other five
fibers are nonlinear function graphs over the complementary
three-space. There is some nonlinear K₂,₂ vertex X whose two
opposite-side neighbors Y,Z are nonlinear: if the sole linear is
in the K₂,₂, choose X on its same side; otherwise any K₂,₂ vertex works.
Then Y,Z are nonlinear graph complements of X, and |Y+Z|≥48.
The 65 nonlinear normalized graph forms in
agent_seven_one_linear_all.py exhaust all such X and prove no
two nonlinear graph companions have a mutual sum of size≥48
(max32, most have no nonlinear companions). Contradiction.

Thus all six high fibers are nonlinear; four K₂,₂ fibers have XOR0.

## 4. Exact K₂,₂ nonlinear skeleton check

Reuse normal form theorem for XOR0 eight-sets from seven-support note.
There are three nonlinear GL/translation classes of ranks4,5,6.
Rank6 has no nonlinear XOR0 complement at all, by
agent_seven_rank_checker.py exact bitset enumeration.

Normalize one of C,D,E,F to the unique rank4 or rank5 seed X.
Enumerate all its nonlinear XOR0 complementary 8-sets by choosing
a sorted clique in the complement-difference Cayley graph. The XOR
condition uniquely determines the last point. Independently translate
each candidate B to canonical representative containing0. There are
704 normalized companions for rank4 X, and 48 for rank5 X.

The two opposite-side fibers Y,Z must be distinct classes among
these, because they sum to ≥48, whereas same-class sum-size ≤29.
Retain all qualifying unordered pairs:
* rank4 X: 14,064;
* rank5 X: 228.

For each pair Y,Z, enumerate nonlinear XOR0 complements W of Y,
retain ranks4/5, require D(W) disjoint from D(Y)∪D(Z) so W also
tiles with Z, and require |W+X|≥48 (same-side sum).

**No pairs in either case have even ONE possible W.**
This is the exact output of agent_support8_k22.py, reproduced in
agent-support8-k22.log (~28 seconds). No A/B shape or singleton
placement enumeration is necessary. All translations used preserve
the tested pair-sum cardinalities and difference masks.

The quotient support-eight architecture is therefore impossible.
