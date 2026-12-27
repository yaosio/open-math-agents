# Exact obstruction for six Sidon quotient fibers

This is a structural restriction for difference bases in F₂¹⁰ of size 50,
not a disproof of their existence. A positive 49-column code corresponds to
a difference basis S of 50 points containing zero, with S+S=F₂¹⁰.

Suppose a 6-dimensional subspace K is chosen, and the support of S in
F₂¹⁰/K ≅ F₂⁴ consists of exactly six points with every nonzero quotient
difference represented once by an unordered pair. (Six is the minimum
possible support; the Sidon condition is forced by the 15 available
unordered pairs and 15 nonzero quotient values.) An example of the quotient
support has labels 0,1,2,4,8,15 in binary. Write S_i ⊂ K for the six fibers
after subtracting quotient representatives.

For each pair i≠j, S_i+S_j must be all K, hence |S_i||S_j|≥64. If one
fiber has at most seven points, the other five have at least ten points,
so the total size exceeds 50. All six have at least eight points, and
at least four have exactly eight. For two such eight-point fibers,
their sum is a bijection from the 64 ordered pairs; equivalently their
sets of nonzero internal differences are disjoint.

## Theorem: four mutually complementary eight-sets in F₂⁶ are affine subspaces

Precisely: if A₁,...,A₄ each have size eight and all pairwise sums are F₂⁶,
then all four A_i are affine 3-subspaces.

Translate each A_i independently to contain zero. Let D(A) denote all
its nonzero internal differences. Then the D(A_i) are disjoint.

### Small rank/difference enumeration

For each possible rank r=dim span(A), choose r basis vectors from A other
than zero and send them to standard basis vectors by a GL(6,2) map.
The remaining 7−r nonzero vectors are distinct members of that r-space,
different from the basis. This reduces the complete difference-size
classification to the following exact loops:

    for r in [4,5,6]:
      base = [1<<i for i in range(r)]
      for extra in combinations([v for v in range(1,1<<r)
                                    if v not in base], 7-r):
        A = [0] + base + list(extra)
        d = len({a^b for a,b in combinations(A,2)})

Counts (repetitions up to basis choice are harmless):
* r=4: 10 size13, 20 size14, 135 size15.
* r=5: 90 size20, 160 size22, 75 size25.
* r=6: 35 size25, 22 size28.

Rank3 is exactly a linear 3-space (D size7). Every nonlinear eight-set
therefore has at least13 differences; rank≥5 implies at least20.

### Case 1: three or more linear fibers

Normalize the first two disjoint 3-subspaces to the horizontal and
vertical axes in F₂³×F₂³. A third complementary linear subspace is the graph
of an invertible linear map; normalize it to the diagonal. Each remaining
eight-set tiles with each of these three subspaces. It is therefore the
graph of a permutation f:F₂³→F₂³ with x+f(x) also a permutation. Independently
translate to f(0)=0. Exhaustively examine the 7!=5040 permutations on the
remaining nonzero elements: exactly48 satisfy the condition, and all have
seven internal differences, so they are linear (see
agent_sixfibers_three.py, log). Therefore the fourth is also linear.

### Case 2: exactly two linear fibers

Normalize both to axes. The other two eight-sets are normalized
permutation graphs, but nonlinear. Translation-canonical enumeration of
the 5040 permutations finds 756 nonlinear graph classes, with internal
difference supports of sizes 13 (294 classes), 22 (294), 28 (168).
All 285390 distinct-class pairs have overlapping nonzero differences
(agent_sixfibers_two_linear.py). Equal-class pairs also overlap. This
contradicts complementary tiling.

### Case 3: exactly one linear fiber

Normalize it to the vertical axis. The other three are graphs of arbitrary
functions F₂³→F₂³. At least one of these three has rank4, since three
rank≥5 differences plus the vertical seven exceed63.
After independent translation and a linear shear subtracting the graph's
values on the domain basis, its function f has f(0)=f(1)=f(2)=f(4)=0.
Its span rank4 then implies the image of f spans one dimension.
Normalize that image to {0,1}. The remaining four graph values
f(3),f(5),f(6),f(7) are bits, not all zero: exactly15 cases.

For each such f, recursively enumerate g graphs normalized g(0)=0,
requiring every pair of graph points to avoid D(f).
Keep only nonlinear g forms whose support size together with |D(f)|
leaves room for 13 further nonlinear differences plus seven vertical
differences; translation-canonicalize. No actual possibilities are lost.
Of 15 f cases, eight have no possible nonlinear g at all, and seven have
exactly six translation classes (all size13 supports). For every f,
no two of its candidate g classes have disjoint difference supports.
Exact recursion and masks in agent_sixfibers_one_linear.py, 0.03s.
Thus three nonlinear companions cannot exist.

### Case 4: no linear fibers

Rank counts above force at least three rank4 fibers: two rank≥5 and
two nonlinear others already need 20+20+13+13>63, while a rank6 and
three nonlinear others need 25+3*13>63.

Write U_i for the 4-dimensional spans of three rank4 sets.
Each D_i⊂U_i misses at most two nonzero elements. Each pair of spans
intersects in dimension at least2 (since ambient dimension6); but since
D_i,D_j disjoint the entire nonzero intersection is covered by their
at-most-four omitted vectors, so the intersection has exactly dimension2.

If the triple intersection has dimension0, the three pairwise intersections
are disjoint outside zero. They require nine omitted incidences in the three
spaces, more than the six available holes. If it has dimension1 with common
nonzero t, at least two D_i omit t, leaving at most four other omitted
incidences. Each pair intersection contains two non-t vectors, different
across the three pairs; those six require six omitted incidences. Impossible.
Thus all three pair intersections equal the same plane H.

Each D_i must contain at least one of the three nonzero elements of H,
and the D_i are disjoint, so each contains exactly one, say d_i, and these
are distinct. Each D_i's two holes in U_i are precisely the other two
nonzero elements of H.

Now a fourth eight-set B that tiles complementarily with A_i contained in
U_i must have exactly two points in each U_i coset: in a coset, each B point
produces eight distinct sums with A_i, and all sixteen must be obtained.
The two B points in a U_i coset differ by a hole in D_i, hence by a vector
in H. Thus every occupied H coset contains exactly two B points.
For each such pair, its difference must avoid every D_i, but all nonzero
H vectors lie in the union of the three D_i. Contradiction.

The theorem holds in all cases.

## Completing the six-fiber obstruction

Any hypothetical size50 difference basis using only six quotient fibers
has at least four affine-linear size-eight fibers by the theorem. Translate
these four separately to linear spaces, which does not change completeness
of any cross-fiber sum or the internal differences.

Normalize three to the two coordinate axes and diagonal. The fourth is
graph of a 3×3 binary invertible matrix M with I+M invertible. Its
characteristic polynomial has neither 0 nor 1 as root, so is irreducible
of degree3. It is similar to multiplication by a generator of F₈.
The two irreducible cubics x³+x+1 and x³+x²+1 are interchanged by
M↦M⁻¹ (coordinate swap). Conjugation by a common basis change preserves
the axes/diagonal, so the four normalized directions can be taken as
vertical, slope0,1,2 in F₈² (using x³+x+1).

The last two fibers have total size18, with sizes 9+9 or 8+10.
Each hits all eight parallel lines in each selected direction (otherwise
its sum with that linear fiber is not all K). Internal differences of
the four linear fibers cover exactly28 nonzero vectors: seven in each
of four distinct slopes. The remaining two fibers must collectively
cover the other35 nonzero vectors, in five other slopes.

### 9+9

Each nine-set meeting all lines in all four directions has exactly one
double line per direction, the others each singleton. Translate x and y
independently to place the repeated horizontal/vertical lines at zero.
Enumerate two points in x=0 and one in each x=1,..,7. Enforce all
four projection occupancy conditions. There are 84 normalized nine-sets.
Check all 3570 unordered pairs (including equal pairs): no union of
internal differences contains all required35 vectors, regardless of
cross-sum completeness. Independent exact Python and SMT checks:
agent_sixfibers_nine.py, agent-sixfibers-nine.log, agent-sixfibers-two-9-9.smt2
(UNSAT ~48s).

### 8+10

The eight-set is a permutation graph, independently normalize to contain0.
There are 12 such eight-sets satisfying the four projection conditions,
all linear. The ten-set x-coordinate multiplicities are either one triple
and seven singleton lines, or two doubles and six singleton lines.
Translate the triple or one double to x=0; in the two-double case,
common nonzero scalar multiplication of both nonlinear fibers and the
four linear subspaces fixes the second double at x=1. The four linear
directions are unchanged under this scaling. Independently translate one
repeated y-coordinate of the ten-set to zero.

Enumerate profiles (3,1,1,1,1,1,1,1) and (2,2,1,1,1,1,1,1), enforce at
most two repeat occurrences in each other selected direction and a repeat
in y=0. (Ten total points and at most two repeats imply every line hit.)
There are 784 and 1350 ten-sets respectively. All 25608 pairs with the
twelve eight-sets fail collective internal coverage of the missing35
vectors. Exact enumeration agent_sixfibers_eight_ten.py and independent
SMT agent-sixfibers-two-8-10.smt2 (UNSAT ~63s).

Thus no 50-point difference basis has support of size six in any
4-dimensional quotient of F₂¹⁰; any successful 49-column code must meet
at least seven cosets of every 6-dimensional subspace. This rules out an
entire narrow algebraic architecture, not the global target.
