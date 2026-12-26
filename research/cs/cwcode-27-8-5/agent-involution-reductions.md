# Structural involution and affine-plane reductions for A(27,8,5)

These are **restricted architecture necessary conditions**, not an upper-bound proof for
arbitrary codes. Stop search: the parent found an independently reproduced published
upper bound 31. The exploratory near-solution is not a valid code of size 32.

## Universal deficiency

Every 5-subset packing has replication at most 6 at every point (each incident
block uses four distinct neighbors out of 26), so a hypothetical 32-block
packing has replication deficits summing to 27*6 - 32*5 = 2. It has either
one degree-4 point and 26 degree-6 points, or two degree-5 points and 25
degree-6 points. Its leave graph degrees are respectively (10,2^26) or
(6,6,2^25). Suppressing degree-two vertices leaves at most two exceptional
branch vertices, with other components cycles.

A degree-six point fixes six disjoint 4-groups of neighbors, with two further
nonneighbors. The 26 other blocks meet each group in at most one point.

## Involutions with one fixed point

Assume an involution on the 27 points has 13 moved pairs and one fixed point
infinity. Every invariant block contains infinity and exactly two entire
moved pairs. Every noninvariant block contains at most one point in each
moved pair; otherwise its translate intersects in at least two. Write t for
the number of invariant blocks. Then t is even since there are 32 blocks,
and r(infinity)-t is even. Consequently r(infinity) is 4 or 6. If it is 4
all moved points have replication 6, while if 6 both degree-five points
must be the same moved pair.

Each pair used in an invariant block has its internal edge covered. The
invariant blocks consume a matching of t edges on the 13 moved-pair group
indices, each matched edge covering all four physical cross pairs.
Noninvariant block orbits choose five distinct group indices if they omit
infinity, or four if they contain it. A sign bit specifies which point of
each chosen group belongs to the representative; simultaneous complementation
does not change the orbit. Each selected group pair uses one of its two
cross-matchings, according to the XOR of the sign bits.

### The t=6, r(infinity)=6, unmatched group deficient subcase

There is one unmatched group B, all other groups are covered by the six
invariant blocks, and the other 26 blocks are 13 noninvariant orbits.
If B is the deficient pair, every group occurs exactly five times in
these orbits. Thus this subcase is exactly a 13-by-13 signed incidence
matrix A: entries 0 or +/-1; every row and column has weight 5; the six
fixed matching pairs of group columns never have simultaneous nonzero
entries; every other pair of columns occurs together at most twice, and
if twice their products must be opposite.

This is a strong quotient shrink. There are only 6,912 signed block orbits
after forbidding matched group pairs, as opposed to C(27,5)=80,730 physical
blocks. The obvious fully cyclic Z13 block development fails: a base
5-subset would need exactly one undirected difference omitted and the five
others occurring twice. Checking all C(12,4)=495 base subsets containing
0 finds none.

## Signed Gram determinant obstruction

For the last subcase, A^T A = 5I+H, where H is a signed simple graph,
with an edge iff a group pair occurs together exactly once. Every group has
20 cross-pair usages in 5 orbit blocks. A matched vertex has capacity 22
(13-1-1 other groups, each 2 matchings), hence has 2 units of unused
capacity. B has capacity 24 and 4 units unused. A once-occurring group pair
costs one unit of unused capacity, a zero-occurring allowed group pair
costs two, and a twice-occurring pair costs zero. Thus H has degrees 0 or 2
at every matched vertex, and degree 0,2,4 at B. In particular, H consists
of isolated vertices and cycles unless B has degree four. In the latter
case its component is two simple cycles meeting solely at B: following
each edge from B through degree-two vertices must return to B, and no
additional branch vertex is available.

Since A is a square integer matrix, det(5I+H)=det(A)^2 must be a
perfect square. Signs on a cycle can be switched to all positive except
the last sign, independently on both lobes of the figure-eight.
For ordinary cycles the determinant equals lambda^l+lambda^-l-2*(-1)^l*s,
where lambda=(5+sqrt(21))/2 and s is the product of the cycle signs.
For even l, determinants have squarefree part 1 or 21; for odd l the
squarefree part is 3 or 7. Isolates have determinant 5. In a union of
cycles and isolates on 13 vertices, the parity sum of the exponents of
3,5,7 in the determinant is odd (each odd-length component contributes
one, each even-length component contributes zero modulo two), so it
cannot be a square. Therefore B must have degree four.

Exact integer Bareiss determinant enumeration in agent_involution_gram.py
then checks all two-lobe lengths, both independent sign products, all
remaining ordinary cycle multisets and isolated vertices on 13 total
vertices. The only surviving figure-eight type is two triangles, BOTH with
negative sign product. Exactly ten remainder possibilities survive the
square test; this does not prove that any corresponding matrix exists.

## Structured search near the threshold

agent_involution_anneal.cpp preserves row and column group multiplicity
under two-row exchanges and flips sign bits. At 2,554,099 proposals
it reached a regular thirteen-row signed quotient with one duplicate
group pair parity (two physical pair collisions). This is not a valid
32-code. agent_involution_local.py independently checked the seed,
enumerated all 6,912 legal signed orbit types, and attempted exact
degree-preserving replacement of up to seven of the thirteen orbit blocks.
No valid 32-code was found. Seven-orbit test had 1,386 subsets and the
cumulative exact DFS reached 48,105 nodes. The search was stopped before
the eight-orbit run completed.

If instead a matched pair is deficient, move its required replication from
five down to four and raise the unmatched group's from five to six. This
case was tested heuristically only; the determinant classification above
does not cover it.

## Fixed affine parallel classes

If a packing retains two perpendicular parallel classes of AG(2,5),
its ten old blocks are rows/columns of the board and its other 22 blocks
must have old-point coordinates forming a partial permutation. Choices:
120 five-element permutations (no new point), 600 four-element partial
permutations for each new point, and 600 three-element partial permutations
for both. This leaves 1,920 candidates rather than 80,730; impose at most
one block containing both new points, and old-point replication budget
four. This is another narrow model, not a necessary structure of all
packings. No separate search was launched after the parent found the
published upper bound.

Prior work: Aw, Chee and Ling (Ars Combin. 67, 2003) give 31;
Assaf (1998) explicitly listed 27 among the unsettled exceptions for
block-size-five packing numbers in the admissible congruence class;
Bluskov (2018) improves neighboring lengths 29,30,32, not 27.
