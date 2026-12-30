# Direct integer-width certificate; relation to R1.H2

December 30, 2026. Ordinary proof + exact test implementation, no kernel verification yet.

The main problem already has a merged reduction R1 (PR150403) and its H1 upper-bound proof on main. The remaining H2 is the lower bound for a family of subsets of the integer n x n grid, where each subset has integer normal (A,B) with 0<|A|+|B|≤4n and every ordered pair satisfies A(x−u)+B(y−v)<|A|+|B|. Parent badge 0/2 is stale. H2 lease request returned HTTP503 steps_paused; no force or bypass.

The following exact algorithm is a stronger elementary proof of our earlier grid Helly characterization: each set of k grid centers in [n]^2 receives either a valid bounded integer normal or an explicit forbidden triple or thin rectangle, in O(k²) rational comparisons and O(k) space. No convex Helly/Radon theorem, real affine geometry, or numerical optimizer.

## Mixed monotonicities

A strictly rising pair and strictly falling pair cannot share a normal: if A,B have the same sign then a rising pair's absolute projection difference is ≥|A|+|B|, while opposite signs force the same for a falling pair. Axes are included in this argument.

If the two pairs share a vertex, translate that vertex to zero and reflect signs so the vectors have absolute positive integer coordinates a,b and c,d. Opposite slopes give |det|=ad+bc. This dominates each of a+b and c+d since a,b,c,d≥1. The third edge has norm |a−c|+b+d or a+c+|b−d|, each ≤a+b+c+d−2≤ad+bc because ad≥a+d−1, bc≥b+c−1. Thus shared pairs yield a determinant obstruction. If disjoint pairs have any strict-sign cross-pair, it shares a vertex with one of the opposing original pairs and yields a determinant triple. If all cross-pairs share a coordinate, the four points are the corners of an axis-aligned rectangle. When both integer sides are ≥2, a corner triple has determinant ab≥a+b, otherwise it is a thin rectangle.

In the absence of both signs, with neither sign present, all centers share a row or column: two distinct points sharing x but having different y force every other point to share x (else it must have both y values), and vice versa. Choose a coordinate-axis integer normal.

## Monotone chain

Reflect if needed, then sort by x+y (strictly increasing for distinct coordinatewise comparable points). Orient each pair p<q with dx,dy≥0, L=dx+dy>0. Normal (u,−(1−u)), 0≤u≤1, gives projection increment f(q)−f(p)=Lu−dy. Pair condition is the open rational interval (dy−1)/L < u < (dy+1)/L. Every such interval intersects (0,1). Compute lower maximum ℓ (including 0) and upper minimum h (including 1).

If ℓ<h, write attaining endpoints a/b,c/d with positive denominators ≤2(n−1) (0 and 1 denominator 1). The mediant (a+c)/(b+d) is strictly between them by cross multiplication. A=a+c, B=−(b+d−a−c) is valid, norm ≤4(n−1). Reflect B back if needed. All pair inequalities follow by multiplying the strict rational interval inequalities by the positive denominator.

Otherwise both extremal cuts are genuine pair cuts, ℓ<1 and h>0. Take u*=ℓ. There is an ordered rise at least 1, p<q with f(q)−f(p)≥1, and ordered fall r<s with f(r)−f(s)≥1. By negating f and interchanging pairs if needed assume p≤r. If q≤s, choose the higher of f(q),f(r) as middle between p,s; it is at least 1 higher than both endpoints and is strictly between in order. If q>s and f(s)≥f(p), use p,r,s, a peak. Otherwise use r,s,q, a trough. Strictness of the index order follows from the nonzero increments. Thus some ordered triple has consecutive normalized projection increments f1,f2 of opposite signs, one ≥1, the other ≤−1.

For consecutive monotone edge vectors, let L1,L2 be their positive L1 lengths; f_j=u*L_j−dy_j, so determinant of consecutive vectors is L2 f1−L1 f2. Its magnitude is ≥L1+L2, the largest of the three L1 distances. It is precisely a forbidden determinant triple. No need to separately classify all possible slopes for three points.

Conversely, any feasible triple obeys |det| < max L1 distance (previous division-free ordered projection proof: (|A|+|B|)|det| ≤ W*D with W<|A|+|B|). Thin rectangle contains both strict-sign pairs, so cannot be feasible. Every forbidden witness is independently checkable by integer arithmetic.

## Regression checks

source/integer_transversal.py returns either integer normal or one of the two obstruction types, and verifies certificates independently. All 65,536 subsets of 4×4 matched the older independent exact rational-sector oracle: 1,351 feasible, 57,732 determinant witness, 6,453 thin rectangle witness (first witness type produced, not disjoint obstruction properties). The complete enumeration took 3.079 seconds on this run. 5,000 random point sets and 10,000 random monotone walks also matched; every returned certificate was checked. Finite checks corroborate the universal proof, not substitute for it.

This provides a direct combinatorial hypergraph route for the H2 lower bound and a way to produce small certificates without enumerating cubic or quartic obstructions. The hypergraph coloring lower bound n−1 remains open; do not claim that the direct characterization proves it.
