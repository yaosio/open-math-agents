# Narrowing the remaining 48-column possibility (49-point basis)

This is a **partial** result, not another unconditional lower bound. The established global bound is 48 columns and the known upper bound 50.

Let A49 be a putative 49-point difference basis. Translate by its XOR, which makes its centroid zero because 49 is odd. Hyperplane pair capacity forces every smaller hyperplane side to be at least16. The following two cases are now excluded and independently audited.

## 16+33 cut — complete exclusion
Parity and norm rigidity give B16+T33 cross convolution exactly 1+B after normalizing XORs; see universal-lower-bound.md. No B affine rank≤6 and no periodic B of any rank by agent-a49-16split-lowrank.md. If T contains the origin, deleting it gives an exact B16/T32 factorization; full rank both factors impossible in F₂⁹ by Östergård–Vardy. Genuine rank8 B reduces to three pairwise exact 16-point tilings over an 8-dimensional span, then impossible in every deficient-rank case (genuine-16-33-rank8.md). Genuine rank7 B yields four ordinary 8-point layers; rank6,5,4 layers excluded by exact finite near-tiling checks; all rank3 layers would lie in a common6-space with pairwise complementary directions, and the B transversals supply a fifth affine3-flat, forbidden by the earlier five-flat theorem (agent-a49-genuine-rank7-layer45.md). If T does not contain the origin, B partitions into four affine2-planes with marked diagonals; the quotient of the affine relation space modulo the four mandatory plane relations classifies signed configurations under the marked stabilizers and GL action. All signed rank7/8/9 shapes fail exact cover and direction checks (agent-a49-signed-r9.md and scripts). Signed rank7/8/9 replays independently repeated, zero unresolved; see independent-A49-16split-audit.md.

## 17+32 cut — complete conditional exclusion, now applicable
Once |W|17 is impossible (the 16+33 cut), consider a 17+32 split. Parity convolution and rectangle-collision parity force the cross excess to be binary of mass32. Equal Parseval implies it equals the translated even fibre; after centroid normalization, the cross convolution is 1+B. The origin-containing odd-fibre case yields an exact tile contradicting Rédei/full rank conditions; the other case partitions the even side into eight affine planes, excluded by a quadratic-radical Fourier argument. All rank cases and small exact checks independently audited. See agent-A49-near-tiling.md, agent-a49-17-quadratic-small.py.

Hence **all nontrivial Walsh magnitudes≤13**. If no18/31 then cap11, if no19/30 as well then cap9. The latter is impossible by the independently audited spectrum enumeration and quadratic-radical proof (agent-A49-cap9-radical.md, agent_a49_cap9_replay.py). Thus it suffices to exclude the following two remaining splits in this order.

## 18+31, maximum Walsh magnitude13 — open
Both sides span the 9D hyperplane affinely. Even B18 has internal pair multiplicity≤7 (ordinary proof with prior covering bound K(8,1)=32 and exact normalized partial-tile checks: agent-a49-18-highmultiplicity.md), and the general A49 cap13 maximum multiplicity cap is10. The whole q_T=0 (normalized odd 31-fibre doubly-even) branch is excluded for both B centroid zero and nonzero; independent audit passed (a49-18-31-doubly-even-odd-fibre.md, agent-A49-18-qTzero-nonzero-centroid.md). Remaining q_T nonzero; under B centroid zero, |Fhat|48 forbidden for F=B+cross excess mass64 (agent-a49-18-F48.md). |Fhat|40 exclusion was withdrawn for a parity orientation error; only partial geometric restrictions remain (agent-a49-18-F40.md). No claim that this cut is fully excluded.

## 19+30 (assuming cap11) — open
Conditional cap11 forces all unordered pair multiplicities ≤4 (universal-lower-bound.md, exact arithmetic/circuit proof). Odd excess support size 30,34,38; if B centroid zero only30, with at least13 of14 high-excess points having maximal multiplicity, T contains its centroid, and B has at most one internal pair whose difference belongs to T excluding0. See a49-19-30 notes and exact parity replays. The identity comes from exact low-degree Walsh moment/nonnegative polynomial certificates, but remaining branches are not eliminated.

## Forced quotient and positive search
Unique-edge Turán argument gives any A49 a tetrahedral root over a 3D kernel, with all other fibres singletons or doubles of its missing direction. All explicit restrictions are in unique-tetrahedron-forced-quotient.md and agent-A49-forced-small-quotients.md. If cap11 and sufficiently concentrated excess then a unique K5 root is forced similarly. The first/second Fourier moment relaxations have not excluded the remaining profiles.
For A50, a unique triangle is guaranteed. The exact two-bit projection lifting method is documented in triangle-quotient-lifting.md; the tested fixed near-seed projected neighborhoods have no valid lift. No valid 49-column construction has been found.

### 20:01 UTC progress
All zero-centroid even-side branches of the conditional cap11 19/30 cut are now excluded analytically, not by a new enumeration. See a49-19-30-zero-centroid-square-closure.md. Key general observation: labeled bipartite square closure propagates the active edge-label set along every edge, forcing regular balanced components; if there are defects, total edge degree discrepancy is at most twice the number of defective wedges. Independently checked the graph argument and every spectral/mass calculation in all three allowed slack cases: energy142 disjoint (284<396), energy138 disjoint (≤356<372), energy142 overlap2 (280<392). Nonzero B centroid remains. The 18/31 cut is still open. No improved universal bound yet.
- Global cap13 rank-zero quadratic phases excluded: q identically0 implies cap9, already refuted; q nonzero linear now impossible by a two-lift signed pair-energy inequality, with published Kurz [46,9,20] uniqueness and exact fourth-moment identities. Root checked source and arithmetic replay. See a49-global-linear-quadratic-exclusion.md and a49_global_linear_quadratic_replay.py. Consequently q polar rank≥2.
- 01:03 UTC solo reconstruction: stronger square-closure argument excludes S30 with |D∩S|=13 or14 in either centroid case, not just zero centroid (a49-19-30-excess-saturation.md). Entirely analytic; all degree-four exact components are affine2-plane cosets, so their sizes are multiples of4; the two exceptional three-neighbor cycles when intersection13 must coincide, forcing a contradiction. Nonzero centroid still allows smaller intersection and S34/S38.
- Solo 01:09 UTC: elliptic rank2 quadratic phase (zero on radical) under global cap13 entirely excluded. Two independent exact calculations rejected all4,368 local candidates; algebraic simplification gives a positive gap 4096×21 without enumeration, see a49-rank2-elliptic-exclusion.md. Hyperbolic/balanced rank2 and higher ranks remain.
- Stronger solo simplification 01:13 UTC: one anisotropic signed moment against the unsigned moment suffices to rule out **both** rank2 phases zero on radical, by gap≥4096 from a one-line polynomial (a49-rank2-zero-radical-exclusion.md). No search or prior cap10 or Kurz classification needed for these rank2 types. Balanced rank2 remains.
- 01:16 UTC: balanced rank2 also completely excluded by exact local pair-count profile enumeration on three-dimensional K: 6,524,677 profiles→6,183,469 valid individual Fourier histograms→2,088 survive whole-kernel inequalities→zero after smaller kernels, 0.602s. Independent direct histogram checker reproduced all counts. a49-balanced-rank2-exclusion.md. Therefore only polar ranks4,6,8,10 can occur.
- 01:24 UTC: both polar-rank4 forms zero on radical completely excluded by exact size8 subspace pruning and new third-moment triple constraints. Full 12.67B/9.15B raw profile composition bounds→16.43M/1.20M nodes→483/83 survivors in1.65s/0.26s→all566 contradicted, independently reproduced by direct histogram propagation. a49-rank4-zero-radical-exclusion.md. Balanced rank4 remains, as do ranks6/8/10.
- 01:29 UTC: generalized labeled-square saturation theorem: for either 18/31 or 19/30 with odd support S the same cardinality as even B, D=(e−1_S)/2 has mass14, and D(S^c)≥2. The proof works for nonbinary multisets and without any Walsh cap; exact components of degree≥6 would consume≥16 half-excess units, so 14 or13 cannot be represented by remaining degree4 components (multiples of4), and a single defect cycle cannot have degree≥4. a49-equal-side-excess-square-general.md. Partial 18/31 S18 restriction, not complete cut closure.
- Solo new 18/31 zero-centroid restriction: odd support must be 18,22,26,30 only. For S34 energy forces two heavy cross shifts of multiplicities10 and6 and total46 rectangles. Intersection10 at heavy shift uses45 diagonal rectangles; any shared internal difference would give ≥2 extra rectangles, so all45 directions distinct. One extra rectangle cannot create multiplicity≥3 at another shift. Contradiction, purely analytic. a49-18-31-S34-exclusion.md.
- 01:43 UTC new rectangle graph constraints finish S30 and S26 in zero-centroid 18/31: exact integer pair-capacity top-k pruning leaves 240/81/8/0/0 histograms for S18/22/26/30/34. Plane-propagation relation C(c_gh,2)=Σ_{F∋g,h}p_F excludes six of eight S26 histograms by tiny affine shape enumeration; remaining two have ≤6 heavy shift sites, each 6-point intersection would have at most one plane (three planes force8 heavy sites), so at most one heavy shift plane and ≤21 heavy-heavy edges versus required24/26. Thus **only S18/22** remain and all cross multiplicities≤8. a49-18-rectangle-plane-obstruction.md.
- 01:50 UTC zero-centroid18/31 S22 completely excluded, S18 exactly eleven still-necessary histograms after colored graphic intersection tests and 80 independently replayed exact Farkas Fourier type certificates. Additional 11+11 exact certificates force normalized T to contain0 and e(B)=0 in eight histograms or≤2 in three. Thus at most one B internal pair difference belongs to T and |B∩S|≤2. See a49-18-zero-centroid-final-eleven.md. No full branch closure yet.

## 02:05 UTC complete zero-centroid 18/31 exclusion
All three final variants of its last histogram now contradicted. Full exact dependency proof a49-18-zero-centroid-final-closure.md, with 2 final integer C² lower-bound certs and exact tiny two-Y geometry checker. Two centers with equal Y=P5 either exceed rectangle budget or force two extra multiplicity≥6 shifts outside P. The last case (three C2 exterior sites with internal edge pattern2,1,1 and three outside-S sites all doubled) forces an eight-point block in T and five B points, demanding five ≥6 cross multiplicities where only three exist. This is a complete zero-centroid half closure under established cap13/cap10, not full 18/31. Nonzero-centroid half remains. Conditional cap11 19/30 still nonzero centroid open.

## 02:17 UTC nonzero-centroid18/31 S38 eliminated
Exact energy98 forces r9 simplex or impossible r10; rank8 simplex forces 12/19 inner fibres with exactly36 inner rectangles. Two remaining simplex extension shapes are excluded by independent tiny clique replay. See a49-18-nonzero-S38.md. Other S18/22/26/30/34 remain.

## 02:24 UTC general 18/31 cross multiplicity cap7
Every r≥8 ruled out under global Walsh cap13, independent of parity histogram. See a49-18-nonzero-S34-rank.md: X8 ranks5/6 exact quotient obstructions, rank7 simplex 13 root profiles all fail eight omitted-vertex refinements (independent C++ replay 0.070s). X9 entails S38, X10 excess>46. Still need the smaller multiplicities.

## 02:26 UTC S34 narrowed to one histogram
The r7/6/3 histogram is now excluded by tight-energy quotient constraints and seven-point simplex parity/geometry; a49-18-nonzero-S34-X7.md. Only r6,6,4,4 plus30 r2 remains for S34.

## 02:29 UTC S34 entirely excluded
See a49-18-nonzero-S34-final.md. Last histogram closes by tight-energy quotient (Sidon) and a short mod8 contradiction (shared plane); independent exact rank5 replay passed. Only S18/22/26/30 nonzero centroid remain.

## 02:36 UTC S30 all r7 cases excluded
S30 27→16 remaining histograms by slack-budget Fourier and simplex refinement; exact independent quotient replays and final small 322-placement check. See a49-18-nonzero-S30-X7.md. General E98 large-intersection lemma also removes r7 in other support sizes.

## 02:40 UTC S30 now 12 histograms
Shared-plane Fourier quotient and refinement eliminate four more complete histograms and two partial cases. a49-18-nonzero-S30-four-heavy.md and a49-18-nonzero-S30-shared-plane-extensions.md.

## 02:45 UTC S30 now 10 histograms
Tight low-slack X6 quotient/extension theorem and heavy graph degrees exclude r6,6,5,3,3 and r6,5,5,4,3. See a49-18-S30-X6-low-slack.md.

## 03:04 UTC stronger global overlap restriction
All 18/31 cross multiplicities≥7 impossible (a49-18-general-X7-closure.md). User-targeted nonzero support branches left S18=150, S22=95, S26=52 histogram candidates from cap6; S30 reduced to9 by additional plane/centroid and L≥27 quotient obstructions. Still no stronger whole-problem bound than48–50.

## 03:10 UTC S30 now eight histograms
Energy102 requires every X6 span excess≤24, via two quotient roots and omitted-vertex refinement (a49-18-X6-L25-E102.md). With E≤110 span excess≤25 general result, the S30 list has eight histograms, exact graph v11.

## 03:14 UTC broad plane-packing reductions
All r6 affine rank3 ruled out; repeated rectangle edges now disjoint doubled K4s. Generalized theorem and exact type-packed degree checks in rectangle-plane-packing-lemma.md and a49_general_plane_pack_filter.py. Remaining nonzero-centroid support histogram counts S18≤96, S22≤71, S26≤41; S30≤7. These are necessary profiles, not actual feasible bases.

## 03:22 UTC S30 six histograms
All size6 intersections at E≤110 are simplex (rank≤4 contradicted by each rank5 extension having one side exactly6). General plane filter v2, exact graph v12. a49-18-X6-lowrank-extension.md. Global 48–50 unchanged.

## 03:32 UTC S30 five histograms
At energy≤110 any X6 span excess≤23. At energy98 span mass23 forces a three-r3 triangle; two such r6 centers would coincide. Thus [6,6,4,3,3,3] removed; E98 S30 with≤1 r3 cap22. a49-18-X6-L24-slack.md.

## 03:37 UTC S30 fully excluded
The final three E102 histograms collapse to 36 quotient classes and all fail exact child refinement/Plotkin geometry. See a49-18-nonzero-S30-final.md. Only S18/S22/S26 remain in nonzero-centroid 18/31.
