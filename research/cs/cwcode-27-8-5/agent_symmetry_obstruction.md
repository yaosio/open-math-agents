# Symmetry obstruction for a hypothetical 32-block packing on 27 points

Independent structural analysis of cwcode-27-8-5. The problem was later
reported solved elsewhere with upper bound 31; no candidate construction
is claimed. This note records an independent restriction on any hypothetical
32-block packing.

Assume 32 blocks of size5 and pairwise intersection at most one. A point
of degree r occupies 4r distinct pairs, hence r≤6. Total incidence is160,
leaving total deficiency 27·6−160=2. Thus either two points have degree5
and all others6, or one point has degree4 and all others6. The leave graph
of uncovered pairs has degree 26−4r at each point: ordinary points
(degree6) have leave degree2, two-defect points have degree6, one-defect
point degree10. Total leave edges31.

There can be no transitive automorphism because uniform point degree
would require 160 divisible by 27.

## 1. Prime order p>5 impossible

By Cauchy's theorem it suffices to consider prime order automorphisms.
An odd prime order automorphism fixes every defective point (of which
there are at most two). For p>5 any fixed point has degree≤6<p for
p≥7, so every block incident with it must itself be fixed. Such a
block cannot contain a moved p-cycle because its size is five.
Consequently every fixed–moved pair is uncovered.

If even one ordinary fixed point exists, this violates its leave degree2,
since there are at least p moved points. If only 1–2 defect fixed points
exist, there are at least25 moved points, exceeding even the maximal
defect leave degree10. Thus no p>5 occurs.

## 2. Order five: only f=2 conceivable

Write f for the number of fixed points and m=(27−f)/5 for moved 5-cycles.
Then f≡2 mod5, f≤22. A fixed 5-block containing a fixed point must be
all fixed; the other kind of fixed block is exactly one moved 5-cycle.
Through an ordinary fixed point there are at most floor((f−1)/4)≤5
fixed-only blocks, so degree6 forces one nonfixed orbit of five blocks
through it. Any nonfixed orbit contains at most one fixed point
(otherwise two blocks in the orbit intersect in both fixed points).
There are ≤6 nonfixed orbits.

Since at most two points are defective, f−2≤6, so f=2 or7.
At f7 the maximum fixed-only blocks through any point is one.
A degree4 defect cannot reach degree4 by fixed-only blocks and cannot
participate in a five-orbit, impossible. If the defects are two degree5,
they also each need a nonfixed orbit, requiring seven such orbits,
impossible. Thus f2.

At f2 no fixed-only block exists, so each fixed point's degree is
multiple of5, hence both fixed points have degree5. They each occupy a
distinct nonfixed orbit (star). The moved points form five 5-cycles,
all degree6.

There are s fixed blocks (whole moved cycles), 0≤s≤5 and s≡32≡2 mod5,
so exactly s=2. There are six nonfixed orbits: two stars and four ordinary.

### Exact f2 orbit-incidence and shift computation

Label the two cycles with fixed blocks 0,1; the remaining cycles 2,3,4.
For each of six nonfixed orbit representatives let a_i be the number
of selected points in moved cycle i. Every cycle with its whole-cycle
block present has a_i≤1. For each other cycle at most two points can
occur in a representative: otherwise the three or more internal pairs
use at least three undirected cyclic distance classes, but the 5-cycle
has only two; duplicate distance means duplicate pair across translations.
At most two doubled occurrences over all representatives in a single
unfixed cycle (one for each internal distance class).

A star row must select its four moved points in distinct cycles:
otherwise rotating the representative repeats a pair involving the
fixed star point. Hence its row entries are binary and sum4.
An ordinary row sums5 and has the respective caps above.
Column sums are (5,5,6,6,6), because every moved point has degree6
and the fixed whole-cycle blocks contribute one to cycles0,1.
For any two different cycles i,j, the number of selected cross-pairs
summed across representatives is Σ a_i a_j≤5: the five relative
shifts are the five orbits of pairs between those cycles.
These constraints exhaustively produce only **14 incidence matrices**,
after sorting the interchangeable star rows and ordinary rows.
(There are five candidate star row types and 22 candidate ordinary
row types before incidence constraints.)

For each incidence matrix, enumerate each representative's chosen
coordinate subsets Q_i⊆Z/5 of the given sizes, with disjoint masks of
cross differences y−x modulo5 for each i<j and undirected internal
distances for each doubled Q_i. Internal duplicates within a single
row are rejected too. This pair-shift test is exact: all simultaneous
translations of a representative cover exactly the pair orbit
corresponding to each selected difference, and two equal masks on
a pair-type imply a repeated physical pair.

Common translation of an entire representative does not change any
of its five expanded blocks. Canonicalize by choosing the
lexicographically least shift that makes a coordinate in the first
nonempty group zero; every orbit has such a representative.
Independent translations of the five moved cycles themselves are
also relabeling symmetries. Normalize the first star's four selected
coordinates to zero. The fifth cycle's translation remains free
until the first subsequent chosen representative using it: choose
its coordinate subset containing zero at that point, without losing
any solutions (all earlier chosen rows omit it). If it is included
in second star, do this there. Common-shift canonicalization and
this gauge are compatible: if the previously unseen cycle is the
first selected group, the canonical representative already contains
zero in it; otherwise translate that cycle while preserving the
earlier group's normalization.

The exact DFS using MRV of remaining compatible representatives exhausts
all 14 incidence matrices with **5,712 visited nodes** and no cap, taking
approximately 0.318 seconds in this run. No coordinate assignment exists.
Reproducible:

    python cwcode27/agent_c5_incidence.py
    python cwcode27/agent_c5_reps.py 200000

The proof of completeness here is the above orbit structure and gauge
arguments; each finite enumeration uses ordinary exact integer
pair masks. No Lean formalization is claimed.

Consequently the hypothetical packing admits no order-five automorphism.

## 3. Order three impossible

Let f≡0 mod3 be the number of fixed points, and m=(27−f)/3
moved triple cycles. Both defects (or sole degree4 defect) are fixed,
so f≥3. An invariant 5-block is either five fixed points (type x)
or one moved triple plus two fixed points (type y). Distinct type-y
blocks cannot use the same moved triple. A nonfixed orbit of three
blocks (type star if a fixed point occurs) contains at most one fixed
point. In such a star the four moved points must come from four
distinct triple cycles, since otherwise a fixed–moved pair repeats.

For an ordinary fixed point i, every one of its pairs with moved
points must be covered: if one pair with a moved cycle is uncovered,
all three are uncovered by symmetry, exceeding leave degree2.
If t_i is number of nonfixed star orbits through i, y_i its number
of type-y blocks, x_i its number of type-x blocks, then

    m = 4 t_i + y_i,
    6 = 3 t_i + y_i + x_i.

The first equation follows from covering each moved cycle once,
a star accounting for four cycles and type-y block one.
Globally Σ y_i≤2m, since a type-y block uses two fixed vertices
and a moved triple at most once. Also Σ t_i≤floor(32/3)=10.

### f=3

No type-x blocks possible; type-y blocks use distinct pairs of the
three fixed vertices, hence at most three. Number of fixed blocks
≡32≡2 mod3, therefore exactly two type-y blocks. Their fixed-vertex
incidence counts are (2,1,1) up to permutation, which determine
degrees modulo3 because every other incident orbit contributes3.
The only available degrees congruent to these residues are
(5,4,4), total deficiency at least5, impossible.

### f=6

At most one type-x block x, and at most seven type-y blocks y.
Fixed block number x+y≡2 mod3. If x=0, y is 2 or 5. The sum of
leave degrees at fixed points is 2f+8=20 because all deficiency2
lies there. With y=2 the 13 uncovered fixed-fixed pairs contribute
26 to this sum, impossible. With y=5, every ordinary fixed point
must lie in at least three type-y fixed-pair edges (it has five
fixed neighbors and leave degree2); at least four ordinary fixed
points would require total y incidence≥12, but 2y=10.
If x=1, each type-y fixed pair must include the one fixed point
outside the five-fixed block and one point in it. Each of the five
block points therefore has total fixed-block incidence 1 or2.
Ordinary fixed points require this incidence divisible by3 since
degree6 and nonfixed orbits contribute3. At least three of the five
are ordinary, impossible.

### f≥9

Use the two global bounds and m=4t_i+y_i for ordinary fixed points:
- m=6,f=9: t_i≤1 hence y_i≥2, and at least7 ordinary fixed points
  give total y-incidence≥14>12.
- m=5,f=12: y_i≥1 per ordinary fixed point. If there are ≥11
  ordinary, Σy_i>10. Otherwise exactly10 ordinary force t_i=1,
  y_i=1 for each, consuming all y-incidence cap and already ten
  nonfixed star orbits. The five type-y blocks then leave at most
  floor((32−5)/3)=9 nonfixed orbits, impossible.
- m=4,f=15: an ordinary point with t_i=0 needs y_i=4; since
  Σy_i≤8, at most two ordinary points can have t_i=0. There are
  at least13 ordinary, so ≥11 stars, impossible.
- m≤3: stars impossible (four distinct moved cycles needed), so
  every ordinary fixed point has y_i=m. There are ≥16 ordinary
  fixed points, contradicting Σy_i≤2m (m≥1 for nonidentity).

This excludes every nonidentity automorphism of order3.

## Conclusion

Any hypothetical 32-block packing would have an automorphism group
that is a 2-group: no order3, order5 or larger prime-order automorphism
is possible. The odd-prime restriction uses only elementary
degree/leave arguments except the tiny exact C5 f2 orbit assignment
exclusion. It does NOT itself prove packing size≤31, nor does it
exclude every even-order symmetry or the asymmetric case.
