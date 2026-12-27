# Binary radius-2 target: exact projective symmetry reductions

Problem asks 49 or fewer nonzero columns in F2^10 whose singles and pairs cover every syndrome. Equivalently A=S union {0} has size<=50 and A+A=F2^10. Translate any difference basis by one of its own elements to arrange 0. Actual LTS checker accepts only positive witnesses.

## Scalar C3 with no other fixed points

Identify F2^10=F4^5, and take scalar multiplication by a primitive cube root. A scalar-invariant A containing 0 and at most50 points is union of at most16 full nonzero orbits (projective directions). Fifteen orbits cannot suffice by counting projectively: 15+3*C(15,2)=330<341 points of PG(4,4). Thus exactly16 directions are needed, and A+A covers iff those directions are 1-saturating in PG(4,4). A witness gives |A|=49 and 48 nonzero columns.

Adding just one extra point w to such an invariant A cannot help: if two distinct nonzero multiples of a missing direction p occur in w+A, their XOR is another nonzero multiple and belongs to A+A, contradicting that the full direction orbit was missing. Thus a noncovered direction cannot be made fully covered by a single extra point.

For selected t projective points, cumulative secant coverage has nominal upper bound t+3*C(t,2). Waste = nominal minus actual distinct coverage is nonnegative and nondecreasing, because one new direction adds at most 1+3t new points. Hence final waste <=35. Counts with t=16 and collinear triple number T give stronger raw multiplicity loss 3T among nonselected external points, implying T<=11.

Every hyperplane H has size85 and outside has256. If i selected points lie inside H, outside nominal coverage is (16-i)+3i(16-i)+2*C(16-i,2), whose excess over256 is 2i(8-i). Thus i<=8. For a partial set maintain inside/outside waste inequalities relative feasible final i. There is a hyperplane with i>=6: for i<=5, pointwise inequality 3*C(i,3)<=5(1-i+C(i,2)) holds. Hyperplane incidence moments sum h_i=341, sum i h_i=1360, sum C(i,2)h_i=2520 give 3 sum C(i,3)h_i<=7505, while every triple belongs to at least5 hyperplanes, giving >=3*5*C(16,3)=8400, contradiction. A maximal-intersection hyperplane's selected points span it: otherwise add any selected outside point to their span to find another hyperplane containing at least one more selected point. So maximal i is 6,7,8.

pg4_projective.py constructs projective incidence masks and monomial basis stabilizer exactly; pilot through t=8, fixed basis, had 4,52,3187 augmentation nodes at t=6,7,8. No general negative claim.

## i=8 branch: exact outside equation and full structured replay

Normalize H as last F4 coordinate zero. Let D be eight chosen projective points in H and B eight chosen affine points outside, represented in F4^4 (last coordinate1). Let U be {0} plus the 24 nonzero vectors on D directions. The 8 sets b+U each have size25, and each pair of B supplies two further outside points of its affine line. Their nominal total is 8*25+2*C(8,2)=256 exactly. All contributions must partition F4^4. As indicator functions on additive F2^8 this is precisely

    1_G = 1_B * 1_U + 1_(w B) * 1_(w² B) - 1_B,

where w²+w+1=0. Convolution of the scaled B sets accounts for the two other affine line points for each unordered pair; diagonal pairs give B itself and are subtracted.

For a nonzero additive-character orbit indexed by F4-linear functional l modulo scalar, let i_l=|D intersect ker l| and x,y,z the three Walsh coefficients of B in its orbit. Since U is scalar invariant, its Fourier coefficient is 4*i_l-7, and subtracting B gives c=4(i_l-2). Exact equation away from trivial character is

    c x + yz = c y + zx = c z + xy = 0.

If c!=0, either all x,y,z zero, or their absolute values all |c| and product sign opposite c. Since B size8, Fourier inversion to four fiber counts yields exact allowed multisets:
* i_l=0: (2,2,2,2) or (8,0,0,0).
* i_l=1: (2,2,2,2) or (5,1,1,1).
* i_l=2: c=0, at most one nonzero coefficient; counts (2,2,2,2), (3,3,1,1), or (4,4,0,0).
* i_l>=3: only (2,2,2,2), since magnitude>8 impossible or sign pattern would give negative fiber count.

Conversely these patterns satisfy Fourier equations (and total trivial-character identity256), so characterize exact outside tiling. In particular all Walsh coefficients divisible by4, implying XOR of eight B elements=0 (each additive-character negative fiber has even size). Translate B to contain0, preserving this zero sum.

### Four B matroid shapes

Seven distinct nonzero B elements have zero XOR. Their F2 rank d=3..6. Up to an F2 basis:
* d3: full subspace.
* d4: relation kernel among seven nonzero points dim3 contains all-ones relation. All other nonzero relations have weight3 or4 (smaller violates distinct nonzero; complement excludes weights5,6). Exactly three weight3 triples, pairwise intersection1; complement of symmetric difference of two triples is third, so all share the one intersection. Shape {0,a,b1,a+b1,b2,a+b2,b3,a+b3} for four independent generators.
* d5: relation kernel dim2, one all-ones and complementary 3-/4-circuits. Shape {0,a,b,a+b,c,d,e,c+d+e} with five independent generators.
* d6: one relation, all seven sum0. Shape {0,g1,...,g6,sum gi}.

For each shape choose first independent F4 pivot generators in order; normalize by GL(4,4) to basis e1..er. Every nonpivot generator lies in F4 span of pivots preceding it, so finite enumeration of these choices exhausts all F4 embeddings up to equivalence (duplicates harmless).

Given B, first form E_B consisting of B plus all other points on its pair affine lines (64 nominal points). Any collision rejects. For each of 85 H directions d, its possible outside contribution is {b+lambda*d:b in B,lambda!=0} of nominal24 points. Keep only size24 disjoint from E_B. Choose eight direction masks partitioning remaining192 by exact cover (branch on uncovered point with fewest available masks). At each cover leaf additionally check H coverage by D secants plus projective directions of B pair differences. Direct final witness verifier checks all1024 binary sums.

pg4_i8_Bshape.py completed deterministic replay in 0.808 sec:
* 187,996 normalized generator tuples, 13,182 unique B sets;
* 12,918 had B-secant collisions;
* 261 more had no possible outside cover from candidate direction masks;
* remaining 3 required exact covers (1,797 recursion nodes total);
* no witness.

This refutes maximal H=8 in this F4 scalar-symmetric subproblem, subject to independent audit of ordinary Python exact replay. It is not a global binary lower bound. First D-first pilot pg4_i8.py independently implements disjoint-neighborhood formulation but was bounded, not exhausted.

For special B subspace d3, exact tiling forces scattered B (B intersect wB={0}); normalize B=F2-span(e1,e2,e3). Quotient of affine space by B has32 cosets, seven nonzero cosets wB already covered by E_B. D directions must have final coordinate1 after normalization, each covers three remaining cosets under scalar multiplication. Choosing 8 triples partitioning all24 cosets is exactly choosing permutation A of F2^3 with b+A(b) also permutation. pg4_i8_subspace.py enumerates 8!=40320, finds384 complete mappings, every one leaves exactly seven H directions uncovered. This is standalone small exact check.

## Order3 mixed fixed2D symmetry

Identify F2^10=F4^4 x F2^2, scalar on first part and identity on second. An invariant A containing0 with size<=50 and enough for sphere bound can be enlarged to one of:
* 16 free orbits +2 fixed points (size50; F={0,alpha} normalized).
* 15 free orbits +all4 fixed points (size49).

Nonzero orbits correspond to projective directions of PG(3,4) in four layers indexed F2^2. Let U_j be selected direction sets of sizes n_j. For target layer d, a pair of distinct directions selected in layers j,l with j+l=d contributes the other three directions of their projective line; equal directions contribute only that direction and possibly fixed syndrome0 in that layer. A fixed point in layer f plus selected orbit in layer j contributes its direction in layer f+j. For d=0, same-layer self sums give every selected direction.

Necessary scalar capacities:
* d=0: sum n_j +3 sum C(n_j,2)>=85.
* d!=0: sum_(f in F) n_(d+f) +3 sum_(j<j+d) n_j n_(j+d)>=85. If d not in F+F, at least one equal direction cross-layer pair is required to cover fixed syndrome, reducing upper bound by2.

Resulting sorted size patterns count13 for t16,F2 and five for t15,F4.
For balanced t16 pattern (4,4,4,4), layer0 raw capacity88 and surplus3. Counting same-layer nominal representations with multiplicity (selected points and three interior points per pair), raw contributions inside any plane are i+3*C(i,2)+C(4-i,2), always even. Thus each of85 planes of size21 requires odd excess at least1; but total plane excess=3*21=63, contradiction. This rules out (4,4,4,4) regardless collinearity. In general layer size n has raw plane parity C(n,2)+n*i mod2 for layer0.

### t15 + all4 fixed: five size patterns, partial exact elimination

Possible sorted patterns: (0,5,5,5), (1,4,5,5), (2,3,4,6), (2,3,5,5), (3,3,3,6).
Last two have layer0 raw excess2. A collinear triple loses at least3 nominal coverage; a coplanar quadrangle with no3 collinear has three diagonal line intersections, also loses >=3. Thus every layer must be a 4-arc (every four points independent). A 6-point 4-arc in PG3(4) is impossible: its [6,4,3] MDS generator would have dual [6,2,5] MDS, requiring6 nonproportional generator columns in F4², only5 directions. Eliminates (3,3,3,6).

For (2,3,5,5), two 5-layers are projective frames, each secant hull size35 and overlap <=2. Normalize first frame to basis4+allones; stabilizer S5 has120 maps. mixed_frame.py --budget 2 enumerates second 5-frame via increasing orbit-min augmentation and exact secant hull overlap budget. Node counts 1,5,47,139,6,0 (198 total), no second frame, exact elimination.

For (2,3,4,6), layer0 raw excess5. The 6-point layer must span rank4 (otherwise hull<=21 vs nominal51). mixed_layers4.py --n 6 4 3 2 fixes projective basis in that layer, uses monomial stabilizer and exact raw-minus-distinct coverage waste in all four quotient layers. It exhausted 32,872 nodes in0.424s, not one compatible 4-point second layer. Exact elimination.

Remaining patterns are (0,5,5,5),(1,4,5,5); any search beyond recorded logs must be interpreted according to whether it exhausted cap.

## References and limits

Primary current 50-column code: Stephen Wu, Covering 1024 syndromes with 50 columns, arXiv:2608.27494 (Table1, Section3). This note's symmetry reductions are distinct from its annealing and from any unrestricted local trade search. No claim of a new positive binary code, no unrestricted lower bound, no external submission.

### Completion of t15 + all4 fixed branch

mixed_layers4.py --n 5 5 5 0 exhausted 35,641 nodes in0.617s; no second 5-layer can satisfy the mixed-secant raw excess. At least one rank4 five-layer is required in this pattern: otherwise each hull lies in a plane and covers at most21, total<=63<85. The full fixed subset allows arbitrary layer permutations (affine group on F2^2 acts as S4), so choosing that layer first is sound.

mixed_layers4.py --n 5 5 4 1 initially reached its pilot cap; with full first-layer projective stabilizer it exhausted1,126,076 nodes in15.181s, all branches refuted. A rank<4 five-layer has hull<=21, intrinsic loss>=14 exceeding layer0 budget8, so first-layer basis normalization is sound. Full stabilizer enumeration tries every ordered image basis within first layer and relative scalars, retaining exactly projective maps that preserve it.

Thus all five t15 layer-size cases are ruled out by the stated ordinary exact replays (subject to independent review). This excludes the invariant A49 case of order3 with fixed2D, not A50=16 free orbits+2 fixed. For the latter only the balanced (4,4,4,4) pattern has been eliminated here.

## 4. Close the scalar F4^5 branch using line projection

Given exact maximal-H=8 replay above, a candidate 16-point saturating set has every hyperplane intersection <=7. Suppose a line L contains ell>=3 selected points. Project the remaining m=16-ell selected points from L to the quotient PG(2,4). Each quotient direction has a fiber of 16 original projective points outside L, and every quotient line lifts to a hyperplane containing L. Let n_P be the number of selected points over quotient point P. Every quotient line has weight <=7-ell.

At any occupied quotient point P, the other quotient weights partition among the five lines through P, so

    m-n_P <= 5(7-ell-n_P),
    m+4 n_P <= 5(7-ell).

For ell>=4 this is impossible with n_P>=1. For ell=3 it forces n_P<=1. Thus the 13 remaining points project to 13 distinct occupied quotient points, with every quotient line containing at most four occupied points.

Take any of the eight empty quotient points P. All sixteen points in its fiber must be covered by secants between selected points from different occupied quotient fibers: pairs on L, within one fiber, or with one endpoint on L cannot reach an empty fiber. A physical secant between distinct projected endpoints maps bijectively to its quotient line (their projected span has rank two), and hence contributes at most one point to P's fiber. If r_i are the occupied counts on the five quotient lines through P, necessary coverage is

    sum_i C(r_i,2) >=16,  sum_i r_i=13,  r_i<=4.

With at most one r_i equal to4, convexity gives the extreme distribution (4,3,3,3,0), sum of binomials15. Therefore each empty P must be incident to at least two lines containing four occupied points. Every such four-line has exactly one empty point (line size5), so at least sixteen distinct four-lines exist. These consume at least 16*6=96 occupied pairs, contradicting the total C(13,2)=78.

No line with three or more selected points can exist. A 16-point saturating set would thus have to be a complete cap. Primary published result *The minimum order of complete caps in PG(4,4)* (2011), DOI 10.3934/amc.2011.5.37, https://www.aimsciences.org/article/doi/10.3934/amc.2011.5.37, establishes minimum complete cap size20 by computer-based classification and code nonexistence. Thus cap16 is impossible too.

**Conclusion:** the full scalar order3 case in F4^5 is excluded by the i8 deterministic replay, the quotient counting argument and established cap result. This includes A49=0 plus sixteen scalar orbits, and A50 formed by adding just one extra point (which cannot fill a missing orbit as proved earlier). It does not exclude arbitrary order3 actions with fixed points or arbitrary nonsymmetric binary difference bases.

## Mixed order-three symmetry: an additional hyperplane-moment filter

For moved space GF(4)^4 and fixed binary space F2^2, take 16 nonzero moved-value orbits in four layers of sizes n_j, plus fixed points 0 and 1. Each layer is a subset U_j of the 85 points in PG(3,4), with overlap across layers permitted. For every projective hyperplane H let i_j=|U_j intersect H|. Quotient by the binary six-dimensional kernel gives occupancy v on GF(4) x F2^2:
v_(0,j)=3i_j+1_{j in {0,1}}, and v_(s,j)=n_j-i_j for the three s!=0.

Any actual witness must cover all 63 nonzero differences in the kernel and all 64 differences in each nonzero quotient coset. Thus sum binomial(v,2)>=63 and every nonzero quotient cross-pair capacity is >=64. The independently derived six-dimensional quotient support>=9 constraint is also used. Enumerate only i profiles satisfying those inequalities.

Write h_i for the number of hyperplanes with profile i. Incidence identities:
- sum h_i=85;
- sum i_j h_i=21 n_j;
- sum binomial(i_j,2) h_i=5 binomial(n_j,2);
- sum i_j i_l h_i=5 n_j n_l+16 |U_j intersect U_l|.

If C_d is the nominal direction-capacity minus 85 for layer d (as in mixed_layers2.py), overlap m_jl=|U_j intersect U_l| entails a loss of at least 2 in C_d whenever j xor l=d!=0. A fixed missing sum in layer d=2,3 requires at least one such overlap. Also sum_{j<l} m_jl<=2 C_0, since a direction occurring t<=4 times creates t-1 duplicate direct contributions and binomial(t,2)<=2(t-1).

This is an LP relaxation of a nonnegative integer hyperplane-profile distribution. Exact infeasibility certificates for canonical ordered patterns (1,4,5,6), (2,8,3,3), (3,4,2,7) are in mixed2_moment_cert.json, with exact integer contradiction right sides -8,-54,-72 respectively. SciPy only proposes multipliers; all coefficients and negative right-hand sides are checked with Python integers. Other patterns passed the relaxation and are not resolved; the proof concerns this C3-symmetric family only, not the unrestricted problem.
