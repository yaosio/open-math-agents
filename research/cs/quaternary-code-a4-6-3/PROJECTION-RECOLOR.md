# Projection recoloring and neighborhood capacity
Dec25, no new record; all negative results below restricted to stated
projected families, not global code upper bounds.

## General projection-degree lemma (ordinary combinatorial proof)
Let C be a q-ary code of minimum Hamming distance d>=3. Puncture any
d-1 coordinates. The projection P is injective, since deleting fewer
than d coordinates cannot merge two codewords. Form the graph on P
with edges for one-symbol Hamming distance. Every vertex has degree
at most A_(q-1)(d-1,d-2) <= (q-1)^2.

Indeed, fix projected vertex p and its omitted (d-1)-symbol suffix z.
Each distance-one neighbor must differ from z in every omitted
coordinate. Any two neighbors have projected distance at most two,
hence omitted distance at least d-2. Their labels form a code over
q-1 allowed symbols in each coordinate with that minimum distance.
Puncturing d-3 of those coordinates leaves two coordinates, with
injective projection; hence at most (q-1)^2 labels. In particular
for quaternary codes the bound is **9**, independent of length and d.
This argument is valid for every actual code and every puncturing,
not only additive ones. It supplies a cheap necessary test before
assigning omitted columns. It is a local bound, not a full characterization.

For the (7,3) additive size512 seed, any two-column puncturing gives
a dimension9 F2 hyperplane in five quaternary coordinates (ten binary
bits). The sole nonzero dual character has nonzero restriction on
every one of the five coordinates (verified all 21 pairs). Independent
per-coordinate symbol relabeling normalizes it to parity of one bit in
each symbol. Every missing projection has exactly ten neighbors in
the hyperplane (two changes per coordinate), so no single missing
projection can be inserted even with arbitrary recoloring of both
omitted columns. All 21*512=10,752 candidate cases are equivalent
under these isometries and hyperplane translations, and all are
refuted by degree 10 > 9, without SAT. Initial SAT case was UNKNOWN
after 33s, superseded by this mathematical proof.

For one removed old projection and two added ones, each addition
must neighbor the removed point. Translate the removed point to 0.
There are only two cases up to coordinate/symbol symmetries: add
two odd symbols in the same coordinate (impossible: each has nine
remaining old neighbors PLUS the other new one, degree ten), or
add unit symbols in two different coordinates. In the latter case
the added labels must differ in at least one omitted coordinate;
normalize to (00,11) or (00,10) by output symbol transformations
and coordinate exchange. Local radius-two SAT on 87 vertices gives
feasible for both; full SAT 513 vertices still UNKNOWN. Not a solution.

## General exact 1-delete degree filtering
On fixed projected P and two additions u,v, compute degree in
P+{u,v}. Any vertex of degree >=11 must itself be removed (new
vertices cannot be removed); each degree-10 vertex must be deleted
or have an old neighbor deleted. Intersect these permissible old
deletion masks; this exactly characterizes whether one deletion
restores the degree<=9 condition. Avoid explicit enumeration of
each old deletion for every pair. On (7,3) hyperplane: 66,977,792
raw triples ->20,480 degree-feasible arrangements in 0.185s (still
all isometric to the one distinct-coordinate case above). On
(6,3)164 omit (0,1): 686,504 raw ->183,804; omit (0,5):212,728.
Lemma not sufficient for 165. See degree_projection_filter.py.

## Exact two-column recoloring beyond degree bound
Puncture exactly two coordinates for d>=3, fix an injective projected
baseline P, ask whether P plus one new projection can be extended.
Pairs with projected distance d-2 must differ in both omitted
symbols. Pairs with distance d-1 must differ in at least one.
All other pairs need no constraint, and below d-2 is impossible.
SAT encode both 4-color assignments and explicit 16 label variables,
with equivalence to the two colors. Each clique of four d-2 edges
uses all four symbols in each omitted coordinate; add entailed
positive clauses and normalize one such clique under color permutations.
Verify automorphism actions on the projected baseline and quotient
candidate projections by the projection stabilizer. Reuse incremental
SAT clauses across all extra candidates and retry only UNKNOWN.
No claim of solver result without explicit UNSAT or valid witness.

For (6,3)164, exact all 15 column pairs by coordinate isometry:
representatives tested (0,1), (0,2) (redundant under full group),
(0,5). 92 extra projections each ->46,46,29 candidate reps.
Naive four-literal pair SAT 92 UNKNOWN after 32s on (0,1); optimized
label encoding/retry exactly 46 NO in 2.47s, 46 NO in 3.70s,
29 NO in 5.44s, no UNKNOWN. All one-column fixed projections also
NO (44 and 40 candidates).
For (8,4)352 all 28 column pairs via 3 coordinate group orbits:
(0,1) 5, (0,2) 9, (0,4)16 projected candidate reps, all NO;
6.47s/.49s/.22s. For (8,5)76 all 28 pairs via 2 coordinate
group orbits: (0,1)18 reps all NO .034s, (0,4) no candidate.
Other two reps redundant but checked. These are exact restricted
families only. Projection-repair with <=1 incumbent projection removed
and 2 additions uses conditional activity, cardinality and full-line
anchors, but (6,3) tests capped UNKNOWN.

## Uniform orbit local search
C5 baseline (6,3)164 invariant under verified order2 and order4
maps, all valid orbits of sizes2/4 respectively. Quotient by orbit
resource conflicts, using exact blocker signatures and normalizer
automorphism. Order2: 1920 valid orbits, 82 incumbent. Up to 10
orbit deletions (=20 words), 40,386 connected support unions in
2.447s, no gain (166 target). Order4: 41 incumbent orbits;
up to10 orbit deletions (=40 words), 65,947 support unions in
6.574s, no gain (168 target). Scope restricted to that symmetry.
Earlier incomplete-cavity connected component theorem: a minimal
deletion support cover's connected components each individually
need more selected nonfree candidates than deleted fixed words.
Use all intersecting selected compatible pairs, so every nonfree
candidate belongs wholly to a component; restore any component with
nonpositive gain, contradict minimality. K6 10,430 connected
components -> only 5 profitable, 5 exact cliques, 8.01s, no gain;
1000 randomized small exhaustive controls passed (143 YES,857 NO).

## Affine hyperplane component lift
A projected word consists of a parity vector a (even) and binary
vector b. Allow independent affine labels L_a b+c_a in F2^4.
For each component L has five distinct columns with both halves
nonzero; exactly 9 possible columns. If a,a' differ in two coordinates
S, cross compatibility is equivalent to c_a+c_a' lying OUTSIDE
the span of {L_a[i],L_a'[i] for i in S} and
{L_a[i]+L_a'[i] for i outside S}. This follows by writing all b,b'
with equal entries outside S. It is equivalent to existence of
a separating binary character h annihilating the span but evaluating
1 on the constant difference. Deleting (a,b)=(0,0) cannot remove
all affine collisions: seven free binary variables, at most four
linear output constraints, at least eight solutions if consistent;
fixed b=0 permits at most four b' values. Thus separation remains
necessary. This converts pair constraints among 512 vertices into
80 component-pair character constraints (each has 15 choices).
With common slope only, five unordered slope types up to symbol and
coordinate permutations; one-delete-two-add case all 750 slope/odd
column/new-label choices eliminated by unary conditions in .172s.
Variable-slope SAT model compact 16 components: current bounded test.
Variable affine slopes: 3,800 SAT variables, 23,780 clauses versus
over 12,000 word-label variables in the direct full model. Both
label types exactly UNSAT within this family (3.425s and 3.206s,
respectively). More flexible piecewise-affine model splits selected
even components on a b coordinate, then uses independent affine
labels per subcube. Generic pair rule fixes b differences outside
the allowed support S to zero; free bits contribute independent
or shared linear generators, and fixed bits contribute offsets.
Bad distances excluded by separating characters. For same-a opposite
subcubes, projected distance1 needs a separating character in each
output half; projected distance2 needs any separating character.
Deletion of origin cannot conceal an affine bad pair: for supported
cross-distances the free dimension exceeds the output rank, while
holding b=0 can eliminate at most one colliding pair due to local
column distinctness. Piecewise-affine trials are bounded, not yet
a result. Any witness receives scalar full-distance validation.
