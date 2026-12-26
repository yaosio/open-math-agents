# No seven-supported quotient difference basis of size 50

Ordinary mathematics with exact finite enumeration, not a Lean proof and not
a global nonexistence result. Combined with agent-sixfibers-obstruction.md,
this proves that any 50-point binary difference basis in F₂¹⁰ meets **at least
eight cosets of every 6-dimensional subspace**.

## 1. Profiles and triple structure

For a 4-dimensional quotient, support size7 must cover every nonzero
quotient difference. Translate one support point to0 and choose a basis of
4 support points; send them to 1,2,4,8. Two additional support points range
over C(11,2)=55 possibilities. Only25 have all 15 nonzero differences.
Each has nine singleton unordered pair classes and six double classes.

For a fiber size vector m with all m_i positive and sum50, q≠0 demands
sum of m_i*m_j over its unordered pair class ≥64; q=0 requires
sum_i C(m_i,2)≥63. Exact integer enumeration in agent_seven_quotient.py
uses singleton product constraints to prune assigned-neighbor bounds,
and AM-GM lower bounds m_i+m_j≥16 on disjoint unassigned singleton edges.
Across 25 normalized supports it visited 1,000 recursion nodes and found
175 vectors (seven per support).

In each support, the nine singleton edges form K₃,₃ on six points and one
isolated point. The six high points form a Sidon six-set. The double
difference classes consist of a pair within one triple and the pair of
the isolated point and the third member of that same triple.
The only size profiles are:
* **low2:** low fiber has size2, six high fibers each8;
* **low1:** low fiber has size1, five high fibers8 and one high fiber9.

Thus any high eight-fiber tiles complementarily (bijective 64 pair sums)
with each opposite-triple high eight-fiber. Within each triple every
pair sum must have size at least48 (low2), or at least55 if the third
high is the 9-set and otherwise56 (low1).

## 2. XOR and linear restrictions

### Walsh-period lemma (base5 agent)

If A+B tiles F₂^d bijectively and |A| is divisible by4, then XOR(A)
is a period of B. Indeed, nontrivial characters satisfy Â(χ) B̂(χ)=0.
For every χ with B̂(χ)≠0, Â(χ)=0 implies exactly |A|/2 elements of A
have χ=-1, an even number. Consequently χ(XOR(A))=1. This holds also
for the trivial character. The Fourier transform of B's indicator is
therefore unchanged by translation by XOR(A); Fourier inversion gives
the claimed period.

Every high eight-fiber in either profile must have XOR zero.
Otherwise its nonzero XOR d is a common period of the at least two
opposite high eight-fibers. Their sum then has size at most
2*(8/2)*(8/2)=32 (quotient by d), contradicting their within-triple
required sum size at least48.

### Any linear high eight-fiber tiles with all high fibers

Translate an affine 3-subspace fiber U to a linear subspace. Across
triples, fullness of U+A is required directly. Within its own triple,
label the other high fibers A,C and low fiber L. The sum U+A is a
union of whole U-cosets, and the missing cosets must be covered by
L+C. Similarly U+C is nearly full. For low2, U+C contains at least
48 elements, hence C occupies at least six U-cosets; C has eight
points, so at most three in any U-coset. Therefore L+C meets any
U-coset in at most six points and cannot cover a missing whole
eight-coset of U+A. Thus U+A is full. For low1, U+C contains at least
55 elements, hence C occupies at least seven U-cosets; C has at most
nine points, so again each U-coset contains at most three C points.
L has size1, so still cannot fill missing eight-coset. This proves
the lemma for both profiles.

* At least three linear high eight-fibers: these tile pairwise. Normalize
  them to axes and diagonal; every other eight-fiber is a graph of a
  complete mapping of F₂³, and the complete 48-case classification
  in the six-fiber note shows it is linear. In low2 all six high fibers
  then linear, giving ≤42 internal nonzero differences plus the low
  fiber's single difference, far short of63. In low1 all five eight-fibers
  are linear and the ninth high fiber must project surjectively along all
  five. It cannot cover the missing28 vectors even if enlarged to size10
  (the five-linear six-fiber obstruction as a special case of the
  four-linear 8+10 check).
* Exactly two linear high eight-fibers: normalize these to axes. Every
  other eight-fiber is a permutation graph; the exact 756 translation
  classes of nonlinear permutation graphs have NO pair with disjoint
  nonzero difference supports. If both sides have nonlinear eight-fibers,
  a cross-triple pair contradicts this. This always excludes low2.
  The only low1 exception is that the two linears and the 9-fiber are
  in the same triple. The 9-fiber hits all eight lines of each axis
  direction, so has unique double row and column. Translate both to0.
  If origin belongs to it, the two other points on those lines can per
  coordinate GL₃ maps be normalized to (1,0),(0,1), leaving 6!=720
  permutation completions. If origin does not belong, normalize the two
  points on each double line to partners 1,2 (any two distinct nonzero
  vectors are independent), leaving 5!=120 completions. Across 840
  normalized 9-fibers and 756 nonlinear permutation graph classes,
  **zero** have full cross sums (agent_seven_two_linear_low1.py, 2.9s).
* Exactly one linear high eight-fiber: normalize to vertical U. Every
  other eight-fiber is a function graph f:F₂³→F₂³. Select a nonlinear
  f on the same side as U (always exists: that side has at least one
  nonlinear eight-fiber), so the opposite side has at least two nonlinear
  eight-fibers. Translate and shear to f(0)=f(1)=f(2)=f(4)=0.
  Four remaining values determine the graph; apply GL₃ on output to
  normalize first encountered independent vectors to successive basis
  vectors. Exactly65 nonlinear forms survive the 8^4 enumeration.
  For each graph f, recursively assign a graph g with g(0)=0 while
  avoiding all differences of f; retain nonlinear forms and translation
  canonicalize. Independent graph companions g,h must have mutual sum
  ≥48 to lie in opposite triple. Exact search finds no such pairs
  (max32; most forms have no nonlinear companion at all).
  agent_seven_one_linear_all.py, 0.09s.

Hence all eight-fibers are nonlinear.

## 3. Zero-XOR nonlinear rank normal forms

For A containing0 and having rank r=4,5,6, choose r elements of A as
basis and send to standard basis. Remaining 7−r elements are distinct
other nonzero r-bit vectors. Exhaustive small loops as in the six-fiber
note, requiring XOR zero, give:
* rank4: 10 choices, all |D(A)|=13;
* rank5: 10 choices, all |D(A)|=22;
* rank6: exactly one choice, |D(A)|=28.

Each rank has a single GL/translation class:
* Rank4: A is half of span U, and its two missing nonzero differences
  d₁,d₂ are both translations to complement U\A. Their sum p is a
  nonzero period. Quotient A by p to obtain four points of rank3 in
  a three-dimensional quotient: 0 and independent basis triple.
  Lift and choose p as fourth basis vector. Thus one standard periodic
  tetrahedron shape (e.g. seed in checker).
* Rank5: two extra vectors XOR to all-ones of the five-bit chosen
  basis. Their supports complement and neither can have weight1 or4
  (the weight1 one would coincide with a basis vector). Thus weights2
  and3, equivalent by permuting basis. Checker seed uses extras3,28.
* Rank6: one extra vector must be all-ones63, unique.

## 4. Exact rank skeleton certificate

The standalone replay agent_seven_rank_checker.py checks the remaining
necessary conditions with 64-bit coordinates only, not raw code search.

For each seed A, construct the graph on the 64 kernel points in which
u,v are adjacent iff u≠v and u+v avoids D(A). A normalized compatible
eight-set B must contain0 and form an 8-clique. Recursive sorted selection
uses bitset intersection with neighbors. After seven points are selected,
XOR(B)=0 determines the last point uniquely; check that it is in the
remaining candidate mask. Retain nonlinear forms and translation
canonicalize (which does not affect difference masks or pair-sum sizes).
This exhausts all possible nonlinear zero-XOR eight-complements of A.
Results:
* Rank6: no nonlinear compatible eight-set, immediately impossible.
* Rank5: 48 complement classes (36 rank4,12 rank5), largest pair-sum
  size52. Thus low1 impossible with rank5 (opposite has ≥2 eight-fibers,
  mutual sum must be≥55). Low2 requires an opposite triple of classes
  with all three pair sums≥48. Graph of qualifying pairs has 228 edges,
  zero triangles. Impossible.
* Rank4: 704 complement classes, 416 rank4 and288 rank5. Since rank5
  and rank6 already excluded, retain only416 rank4 classes for any other
  eight-fiber.

Low1: choose A in triple containing the 9-fiber. All three opposite
eight-fibers must have mutual sums≥56, since their entire triple has
size8 each. Among A's 416 rank4 companions, qualifying graph has
96 edges and zero triangles. Impossible.

Low2: each opposite triple B,D,E corresponds to a triangle of
qualifying pair-sums≥48. There are 85,248 such triples. For each,
enumerate all nonlinear zero-XOR complements C of B, retain rank4
classes, and require D(C) disjoint from D(B)∪D(D)∪D(E) and
|A+C|≥48. At least two distinct such classes must exist for the
remaining two fibers on A's side (same-class pair has sum size≤29
and cannot qualify). Exact check finds fewer than two for every
opposite triple. Hence low2 impossible.

This proof uses necessary constraints only: no untested assertions about
the exact low-fiber compensation placement are needed. All translation
normalizations in the finite checks preserve the tested pair-sum
cardinalities and internal difference masks.
