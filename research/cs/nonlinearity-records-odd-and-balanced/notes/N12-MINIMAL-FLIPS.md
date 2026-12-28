# Balanced n=12: minimal positive-flip constructions

Target NL ≥ 2012 means max |W| ≤ 72. Starting from a bent truth table
with W(0)=64, balance requires 32 more zero→one than one→zero flips.
The following results concern exactly 32 flips, all from zero to one.
They exclude restricted constructions only, not the general target.

## Quadratic bent seeds: affine span dimension at least 10

Write q(x,y)=x·y on F2^6×F2^6, and D⊂{q=0}, |D|=32.
After flipping D the Walsh spectrum is 64(-1)^q(w)−2 F_D(w), where
F_D(w)=sum_{z∈D} (-1)^(w·z). Since |F_D|≤32, the requirement is exactly
C(w)=(-1)^q(w)F_D(w)≥−4. Equivalently, each negative sign set on D contains at most 18 points.

Normalize an affine span by taking a point of D to zero: the affine
isometry z→z+a+B(z,a)a, for q(a)=0 and polar B, preserves q and the
family of signed correction constraints (on the Fourier side, an affine
symplectic relabeling). Then let K be the ordinary dot-product orthogonal
complement of span(D), dim k. For w∈K, F_D(w)=32, hence q(w)=0.
Thus K is totally singular for q; using a Witt basis, assume K spans
the first k x coordinates, so D has those x coordinates zero. This
normalization preserves the signed Fourier test. Equivalently interchange x and y.

In the remaining 12−2k coordinates z, let s_z count the D points in
the corresponding k-dimensional free fiber. Only q(z)=0 may occur,
0≤s_z≤2^k, sum s_z=32. At each nonzero character of the free fiber,
the other k dual coordinates can reverse the q sign without changing
F_D; consequently absolute Walsh sums are ≤4. Parseval gives
sum s_z² ≥ 32·2^k−16(2^k−1) =16(2^k+1).
On the zero character of the free fiber, the signed Walsh test is exactly
sum_{z:q(w)+w·z=1} s_z ≤18 for every w in F2^(12−2k).

* k>6 impossible by total singularity. k=6 gives one s=32, sum squares 1024<1040.
* k=5: three possible z, each is the unique negative point for one w;
  all s≤18, so sum squares ≤18²+14²=520<528.
* k=4: ten q-zero points; each appears in 6 negative sets, each pair in 2.
  Summing the six inequalities containing a point gives 64+4s≤108, so s≤11.
  Every pair is in a common negative set, s_i+s_j≤18. If largest ≤8,
  sum squares≤256. If largest 9,10,11 the convexity upper bounds are
  respectively 9²+9²+9²+5²=268; 10²+8²+8²+6²=264;
  11²+7²+7²+7²=268. All below required 272.
* k=3: 36 q-zero points; each negative in 28 rows, pair in 12, triple in ≥4.
  Summing rows containing one point gives s≤7. Summing rows containing a pair
  gives 12(s_i+s_j)+4(32−s_i−s_j)≤216, so pair sum≤11.
  Parseval requires sum squares≥144. These simple integer constraints leave
  exactly 24 sorted positive profiles. Fixing the largest location at zero is
  legitimate by the affine q-isometry above. Direct exact placement of the
  24 profiles with the 64 negative-set inequalities gives zero solutions.
  Independent standard-library certificate `source/n12_codim3_verify.py`
  uses only one normalization, no centroid or second-point symmetry, 41,394
  nodes and ~0.63s. A second bitset implementation checks the same profiles
  in 2,880 nodes with both first and second points normalized.

Hence a 32-flip improvement from a quadratic bent seed needs affine span ≥10.
The lifting argument is exact, but it does not exclude nonquadratic seeds,
more than 32 flips, or unrestricted balanced functions.

## Maiorana–McFarland seeds: eight affine planes cannot work

Consider any bent f(x,y)=x·π(y)+g(y), π a permutation of F2^6.
Suppose D consists of four points forming an affine 2-plane in each of
exactly eight distinct y fibers Y. Its contribution h_y(u) to F_D(u,v)
is either 0 or ±4, nonzero exactly on the 4-dimensional annihilator
P_y of the direction of the plane. At each u, the signed correction divided
by 4 is an integer Walsh polynomial P(v)=s(-1)^(v·y*) sum_{y∈Y} h_y(u)/4 (-1)^(v·y),
where y*=π^{-1}(u) and s=(-1)^g(y*). The bound is P(v)≥−1.
At u=0, all 8 coefficients are +1 before shift; P is even, hence nonnegative.
Its mean is zero if y*∉Y, impossible (not identically zero), so y*∈Y,
and positive-flip condition implies s=+1. Its constant coefficient is 1.
For a nonnegative finite Fourier polynomial with coefficient magnitudes
0 or 1 and constant 1, each nonzero coefficient attains equality in
triangle inequality; therefore wherever P>0 the corresponding character
is constant. Products show all characters in their span also attain
coefficient magnitude 1. Its support in frequency is thus a subspace.
Consequently Y is an affine 3-flat.

For any u with y* outside this flat, some v translation flips the sign of
P without changing its magnitude (all y−y* lie in one nonzero affine
hyperplane). Thus |P|≤1. Parseval implies at most one of the eight h_y(u)
can be nonzero. There are 56 such u and 8 remaining u (each at most eight
nonzero h_y), total incidence at most 56+8·8=120. But each P_y has size16,
so total incidence is exactly 8·16=128. Contradiction.

No need to search any of the eight-plane direction or offset configurations,
or any of 64! permutations π, or g choices, for this particular fiber shape.

## All MM minimal flips with y-support in an affine 3-flat are impossible

This is stronger than the eight-affine-plane result: D_y may be arbitrary
subsets in each fiber, including empty fibers. Let Y be an affine t-flat,
t≤3, containing the y-support. Enlarge Y to a 3-flat if needed, and relabel
its eight locations by F2^3. Let s_y=|D_y|, sum s=32. For each u define
h_y(u)=sum_{x∈D_y}(-1)^(u·x); hence |h_y|≤s_y, h_y≡s_y mod2, and
sum_u sum_y h_y(u)^2=64*32=2048 by Parseval in x.

For each of 56 u whose chosen center π^{-1}(u) lies outside Y, all eight
Walsh combinations of h have magnitude≤4 (independent sign reversal).
For each of the eight inside centers j, exactly one u has π^{-1}(u)=j.
Positive flips imply h_j=±s_j; global sign may normalize it to +s_j.
The eight signed combinations C(v)=(-1)^(v·j)∑_y(-1)^(v·y)h_y satisfy
C(v)≥−4. Because C+4 is nonnegative, each coefficient has magnitude at
most its constant coefficient s_j+4, hence |h_i|≤min(s_i,s_j+4), rounded
down to parity s_i. This gives safe local energy upper bounds.

There are exactly 3319 sorted size profiles s of length eight. For outside
rows, enumerate the 5^8 possible W vectors in {-4,-2,0,2,4}^8 (all sums
are even); invert by exact integer Hadamard matrix/8, retain integer h,
and classify by sorted absolute magnitudes of each parity. Only 17 distinct
such patterns exist (5/4/4/2/2 by count of odd coordinates 0/2/4/6/8).
Matching magnitudes to sorted s, plus the inside coefficient bounds,
leaves 125 possible size profiles, in 330 affine orbits. Replayer:
`source/n12_mm_yflat3_bound.py`, `source/n12_yflat3_orbits.py`.
The group of 1344 affine permutations of F2^3 relabels all local tests.

Compute exact inside maximum energy by 16 sign patterns (translation in
v can normalize signs of three basis coefficients), and search downward
from individual magnitude caps. If a signed Walsh row falls below −4,
at least one of its negative terms must decrease in magnitude (by steps
of 2) in any feasible descendant. Branch only on those negative terms;
energy monotonically decreases and memoized states can be reused. This
leaves one orbit with total energy upper bound exactly 2048, after 4,986,973
small nodes in 0.7s including program startup. Independent NumPy exact
signed-vector enumeration, no sign normalization or branch pruning,
replays all 330 orbits in ~10.1s (`source/n12_mm_yflat3_verify.py`).

The sole size pattern is (2,2,2,6,2,6,6,6), with each of 56 outside rows
energy16, and inside maxima (128,128,128,160,128,160,160,160).
Equality forces all maxima. Each 6-point fiber attains |h_y|=6 in exactly
7 of the 8 inside rows, and never outside (each |h_y|≤4 by Fourier
inversion). But the Walsh characters whose sum on a set of size6 has
absolute magnitude6 are precisely those annihilating all pair differences,
a linear subspace; their number is a power of two. Seven is impossible.
Thus every minimal flip construction with y-support in an affine flat of
dimension at most three fails, for any MM π or g, and arbitrary D_y.
