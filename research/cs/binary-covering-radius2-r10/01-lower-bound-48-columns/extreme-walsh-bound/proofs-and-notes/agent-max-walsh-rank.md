# Eliminating high-rank maximal-Walsh subspaces in an A48 difference basis

Ordinary exact proof, not Lean. Suppose A size48 in F2^10 covers all nonzero differences. Let m(g) be unordered pair multiplicity, e(g)=m(g)-1 for g≠0, e(0)=0. Total excess E=105. For nonzero t, W_A(t)^2=46+2 W_e(t)≤256. Equality iff t annihilates support of e. Thus T={0}∪{t:|W_A(t)|=16} is a linear subspace; H=T^⊥ contains all excess directions. Write r=dim T, quotient Q=F2^10/H, n_x=|A∩(x+H)|. Every nonzero quotient shift has exactly |H| unordered cross-fiber pairs, and their sums individually have multiplicity one. In particular any two distinct fibers have n_x n_y≤|H|. Their internal nonzero difference supports must also be disjoint: repeated internal direction in two fibers would create repeated cross-fiber pair sums. All H differences must occur in some fiber. Thus any nonzero g∈H has m(g) equal to the contribution of just one fiber.

Fourier Parseval on Q gives Σn_x²=(48²+(2^r−1)16²)/2^r=256+2048/2^r.

## 1. Eliminate r≥6

|H|≤16 and no affine 4-flat can be contained in A: augment A to a 50-point difference basis if necessary and apply the independently checked no-affine-4flat theorem. Every fiber has size≤15. Internal difference supports disjoint therefore m(g)≤7. Thus E≤(|H|−1)·6≤90, contradiction.

## 2. Eliminate r5

|H|=32, Σn²=320, total internal pairs=(320−48)/2=136. Some direction among31 has m≥5, so maximum fiber size a≥10. Every other fiber size≤floor(32/a). Therefore

    a²+48−a ≤ Σn² ≤ a²+floor(32/a)(48−a).

Direct integer substitution 10≤a≤32 leaves only a16 or17: for 10..14 the upper bound <320, a15 upper291, ≥18 lower>320. Equality in each remaining case forces a16 with sixteen 2-fibers, or a17 with 31 singletons.

For a16, translate big fiber into linear H, name its subset A0. In each of the sixteen double fibers q, the 16·2 cross pairs with A0 exhaust the whole q-shift. If g_q is the direction of the double pair, A0+g_q=H\A0. All sixteen g_q distinct by internal support disjointness. Hence any g_q+g_q' is a translation period of A0, giving period subgroup of size≥16. Since |A0|=16, A0 must be a coset of a 16-element subgroup, forbidden affine4-flat.

For a17, translate A0 to contain0, define f(0)=0 and f(q)∈H as the singleton representative in each q≠0 under a fixed linear splitting. Put D={0}∪(H\A0), size16. For any q≠0, cross pairs with A0 fill A0+f(q); the other fifteen unordered singleton pairs must fill its complement exactly. Including the pair with f(0), unordered derivatives of f along q are therefore precisely the multiset f(q)+D (each output once). For λ∈H* let g=λ∘f. Then C_g(q)=c(-1)^g(q) for q≠0 with c=2 Dhat(λ) a multiple of4, and C_g(0)=32. Fourier transformation gives W_g(t)^2=32+c(W_g(t)−1). For integral Walsh coefficients the discriminant c²−4c+128=(c−2)²+124 must be a square. Among c=-32,-28,...,32 only -28 and32 satisfy this (direct finite arithmetic in script). Thus Dhat∈{-14,16}. Since 0∈D, sum of its 32 Walsh coefficients is32. Exactly sixteen coefficients must equal16. But Dhat(λ)=16 iff λ annihilates span(D); that space would have size16 and span(D) dimension1, impossible for |D|16. Contradiction.

## 3. Eliminate r4 occupancy profile 8^6

Since n inverse transform of coefficients 48,±16, enumerate the 2^15 sign patterns and keep nonnegative integral n arrays. Only three profiles: six8+ten0, one16+eight4+seven0, one18+fifteen2. This section excludes the first.

H has size64, and Q has16 elements. Every nonzero shift has exactly64 cross pairs, so each pair of distinct 8-fibers tiles H by itself. Consequently their Walsh supports excluding trivial character are pairwise disjoint (Fourier transform of a tiling product). Their nonzero internal difference supports are pairwise disjoint and cover all63 nonzero H vectors.

For each individual 8-point fiber define d=#nonzero internal differences and s=#nontrivial characters with nonzero Walsh coefficient on H. After affine translation into its rank-r' affine span, 3≤r'≤6, choose any affine basis and normalize to (0,unit vectors), adding the remaining 8−r'−1 points in F2^r'. Enumerating all such remaining point subsets is exhaustive (only C(11,3)=165, C(26,2)=325,57 possibilities for ranks4,5,6). Lift Walsh count by factor2^(6−r'). Exact results in agent_max_walsh_rank.py show unique possible multiset of six (d,s) pairs with Σd=63 and Σs≤63: five (7,7) and one (28,28). The former are precisely affine3-flats, the latter rank6 unique normalized set {0,e1,...,e6,63}. Its differences are all vectors of weights1,2,5,6, so the remaining 35 H vectors (weights3,4) would have to partition into five nonzero 3-subspaces. Enumerate every possible independent triple from these 35 vectors, retain 3-subspace only if all seven nonzero vectors lie in complement; gives 30 candidates. Simple exact cover choosing any uncovered vector and recursing on disjoint 7-sets gives no partition. Thus this occupancy profile impossible.

This leaves r≤3 and r4 profiles (16,4^8),(18,2^15); cases r0 (no maximal Walsh) and lower rank are not addressed. Reproducer agent_max_walsh_rank.py and log agent-max-walsh-rank.log; no external writes.

## 4. Eliminate r4 occupancy profile (18,2^15)

H size64, quotient Q size16, A0 size18 and fifteen double fibers. Let D consist of the fifteen distinct pair directions g_q within double fibers. A0 differences avoid D by disjointness.

For λ∈H* nonzero let Fλ(q) be the signed sum of λ over the fiber q (use fixed linear splitting). Then Fλ(0)=A0hat(λ) is even, and Fλ(q)∈{0,±2} for q≠0, nonzero iff λ(g_q)=0. Since all excess directions lie in H, any two ambient characters restricting to λ have identical W_A². Thus all sixteen Walsh coefficients of Fλ on Q have equal absolute value w. Here w≠16 by maximality of T; w≠14 by the already established parity cross-convolution exclusion of a 17+31 split. Divide Fλ by2 to get integer G, flat Walsh magnitudes w/2. If k=#{g∈D:λ(g)=0}>0, some G(q)=±1; Fourier inversion says 16G(q)=(w/2) times integer, so w/2 is a positive divisor of16. Since w≤12, w∈{2,4,8}.

Let σ be XOR of all A, necessarily in H (each t∈T has even split16/32). If σ≠0, for each of 32 λ with λσ=1, w≡2 mod4. Then k>0 forces w=2 and by Parseval G(0)²+k=(w/2)²=1, so k≤1, also true if k=0. Thus these 32 λ must each evaluate1 on at least14 of D. But summing instead over g, any g≠σ evaluates1 on exactly16 of these characters, and at most one g=σ evaluates1 on all32. Hence ≤15·16+16=256 total ones versus required ≥32·14=448. Contradiction; σ=0.

Now w≡0 mod4 for every λ. If k>0, w=4 or8. The equation G(0)²+k=(w/2)² with integer G(0), 1≤k≤15 yields k∈{3,4,7,12,15}. Also k=0 possible. Across 63 nonzero λ let x_k count these k values. Exact double count:

    Σx_k=63,
    Σ k x_k=15·31=465,
    Σ k² x_k=465+15·14·15=3615,

because each nonzero g is annihilated by31 nonzero characters and each distinct pair by15. Let s_D be XOR of D. Parity k even iff λ(s_D)=1 (since |D|=15 odd), so x0+x4+x12 is 0 if s_D=0 and32 otherwise. Enumerate this six-variable integer system by choosing x0,x3,x4,x15 and solving linear equations for x7,x12; unique solution x7=60,x15=3, all other zero (script exact). Thus 3 nonzero λ annihilate all D, so span D dimension4. D size15 comprises every nonzero element of its span. No two A0 elements may have difference in D, so A0 has at most one element in each of four cosets of span D in H. Contradicts |A0|=18.

Remaining maximal-Walsh rank-four profile is (16,4^8), plus lower-rank and rank-zero cases.

## 5. Eliminate final r4 occupancy profile (16,4^8)

Translate big fiber to 0 in Q=F2^4; denote its H subset A0 (size16). Eight small fibers each size4 at support S. For every q∈S, pair between big and small fiber already uses all 16·4=64 crossing representations. Thus S∩(S+S)=∅. A sum-free half-sized subset of an elementary binary group is an affine hyperplane coset: for each s∈S, S+s is disjoint S and same size, hence equals complement. Consequently differences of elements of S stabilize S, period subgroup is exactly half-size, and S is its coset.

For any nonzero λ∈H*, define Fλ(q) signed fiber sum as before. Fλ is supported at0 and the coset S. Inverse Fourier flatness on Q implies for paired characters differing by the quotient character of S, W=a+b and a−b have same square, hence ab=0. Here a=A0hat(λ). If a≠0 all b vanish, so all Fλ(q)=0 on S. Otherwise, up to a fixed sign, restriction Fλ to S identified with 3-bit group has flat Walsh coefficients of absolute value w≤12 (and w≠14 or16 as above).

A small fiber size4 is either affine2-flat or affine-independent tetrahedron. Let c count tetrahedra. A tetrahedron has 3D span of differences, with six nonzero differences all except its nonzero XOR d_i. Affine plane has 2D span, all three nonzero differences, XOR0. Their difference supports are disjoint between fibers and jointly with A0 cover63 H directions. Thus A0 has d0=63−3(8+c)=39−3c nonzero differences.

For a nontrivial character λ let k=# small Fλ values of magnitude2, and j=# magnitude4. Magnitude2 occurs iff tetra XOR d_i has λ(d_i)=1. Magnitude4 iff λ annihilates small fiber's difference span. If k+j>0 then A0hat=0. Divide the small Fλ by2; resulting values ±1,±2,0 have Walsh magnitudes w/2 on 8-point domain. If k>0, Fourier inversion at a ±1 entry forces w/2 divisor8, so w/2∈{1,2,4}. Parseval gives k+4j=(w/2)². If k=0 and j>0 divide instead by4; signed ±1 values force w/4 divisor8, so w/4∈{1,2}, and j=(w/4)². Including k=j=0, all possible pairs (k,j) are

    (0,0), (1,0), (4,0), (4,3), (8,2), (0,1), (0,4).

Here (8,2) is in fact impossible since k+j>8; allowing it is harmless when considering k except j parity below, where c4 makes k8 impossible.

**c=0:** j∈{0,1,4}. Each affine 2-span has 15 nonzero annihilating characters; each pair of such spans intersects trivially by difference disjointness, so its sum dimension4 has 3 nonzero annihilators. Hence Σj=8·15=120 and Σj(j−1)=8·7·3=168. This forces fourteen j4 and sixty-four j1 among only63 nonzero λ, impossible.

**c>0:** Every tetra XOR d_i is translation period of A0. Indeed any λ evaluating λ(d_i)=1 gives Fλ magnitude2, hence A0hat=0; Fourier inversion then proves translation by d_i leaves A0 unchanged. Thus span P of these periods, nontrivial, also stabilizes A0+A0, whose size d0+1=40−3c must be divisible by |P|. In particular c even.

- c2: there exists λ evaluating1 on both nonzero tetra XORs (equal or independent), giving k2 forbidden.
- c6: |A0+A0|=22, divisible by |P| power2≥2, so |P|=2. All nonzero tetra XORs equal, some λ gives k6 forbidden.
- c8: |A0+A0|=16=|A0| forces A0 a coset of subgroup (translate to contain0 then A0+A0=A0), forbidden affine4-flat.
- c4: the linear map λ→(λ(d_i)) for four tetrahedra has possible nonzero weights1 or4. All four columns nonzero. If it contains a unit vector, any other nonzero independent image word would give sum weight2 or3; hence image would be one-dimensional supported in one coordinate, impossible. Thus its only nonzero image is all-ones, forcing all four d_i=d. Each tetra span contains d and its six other nonzero elements are differences. Disjoint difference supports force two tetra spans intersect exactly in ⟨d⟩. A tetra span and affine plane span intersect trivially (all nonzero except d are tetra differences, while d is an A0 difference). Two affine plane spans also intersect trivially. Therefore among 4 tetra +4 affine spans, nonzero common annihilator counts are: tetra-tetra sum dim5 gives1; tetra-affine sum dim5 gives1; affine-affine sum dim4 gives3. Count Σj(j−1)=2(6·1+16·1+6·3)=80. But with c4 the possible j values listed above are 0,1,3,4, each j(j−1) divisible by6. Impossible.

Thus all maximal-Walsh subspace ranks r≥4 are excluded. Remaining A48 possibilities r=0,1,2,3; no full lower-bound proof.

## 6. Eliminate r2 occupancy profile (16,16,16,0)

H size256, Q size4. Each pair of distinct occupied fibers has 16·16=256 cross pairs and tiles H exactly; their nonzero Fourier supports are pairwise disjoint. Every fiber spans H affinely, since a nonzero λ annihilating its difference span would yield absolute Walsh16, and hence enlarge T (the other fiber Walsh values vanish by pairwise tiling). Each fiber centroid is zero: if one has nonzero centroid z, its Walsh coefficients are nonzero whenever λ(z)=1 (16-point even total, odd weight). Both other fibers have Walsh zero on those characters, forcing both invariant by z, hence both have internal difference z, forbidden.

We need a useful discrete Walsh-support bound for any 16-point set X of affine rank8 in H with XOR0 and no nontrivial absolute Walsh≥16. Then each nontrivial W is 0,±4,±8,±12, counted x_j for |W|=4j. Parseval gives sum x_j=255, x1+4x2+9x3=240. The affine-evaluation code C={ (λ(x)+b)_{x∈X} } has dimension9, even, contains all-ones. For j even, the dual weight coefficient is

    B_j = [binom(16,j)+Σ_{h=0..3} x_h K_j((16−4h)/2)]/256,

with ordinary binary Krawtchouk K_j; every B_j is nonnegative integer. B4 counts affine planes contained in X, since a dual word of weight4 is a four-point zero-sum set.

Weight-two words in C correspond exactly to x3, one weight2 affine function per |W|=12 character. Define equivalence relation on coordinate positions i~j iff i=j or e_i+e_j∈C. Transitivity is linearity. If class sizes are c_i, then x3=Σ binom(c_i,2), and the span of weight2 words has dimension 16−#classes (even weight per class); all-ones lies outside if any class odd. Thus 16−#classes+[some class odd]≤9. Every support of a dual word, in particular every affine plane, is a union of entire equivalence classes (orthogonality to all weight2 words). Enumerate every integer partition of16 satisfying dimension bound. For each partition enumerate all unions of classes of size4; count distinct triples inside these unions. Every affine plane contributes four triples, and no triple belongs to two actual affine planes (fourth element uniquely their XOR). Hence B4≤min(number of permitted 4-sets, floor(number of permitted triples/4)). Maximize bound over partitions having same x3.

Exact enumeration of x3,x2, recovering x1,x0 from Parseval, and retaining only nonnegative integer dual coefficients and the partition B4 bound, gives 169 valid abstract spectra; minimum nontrivial Walsh support x1+x2+x3=86. This is an exact integer finite arithmetic lower bound, not a realization claim. Reproducer agent_weight2_walsh_bound.py and log agent-weight2-walsh-bound.log. Three pairwise-tiling fibers therefore force at least258 nonzero Fourier support points, exceeding available255 nontrivial characters. Contradiction.

The script also derives the corresponding support lower bound234 for full affine rank9, useful for the rank1 exact tiling if its 16-point factor has centroid0 (as follows from large factor period exclusion).

This eliminates one rank2 profile; (24,8,8,8) remains.

## 7. Rank1 closed by a prior full-rank tiling theorem (also shortens §6)

This is a **literature-based** proof, not another independently reproduced classification. Östergård & Vardy (2004), *Resolving the Existence of Full-Rank Tilings of Binary Hamming Spaces*, SIAM Journal on Discrete Mathematics 18(2), DOI 10.1137/S0895480104435804, establishes that full-rank tilings of F2^n exist iff n≥10. Publisher abstract: https://epubs.siam.org/doi/abs/10.1137/S0895480104435804 . Here full-rank means both factors generate the whole group after each independently translated to contain0. This is also the Rédei property for n≤9, as stated in the primary literature survey/theorem list https://www.tcs.hut.fi/Publications/haha/redei128.pdf#page=6 . Earlier n=8 proof: Trachtenberg & Vardy, https://ipsit.bu.edu/documents/8tiling_web.pdf .

For maximal Walsh rank1, Q has two fibers sizes16 and32. Their cross pairs exhaust the 512-point H exactly once, hence H admits a direct tiling by the two fiber subsets after choosing a linear splitting. Both factors must have full affine rank9: otherwise a nonzero λ on H is constant on one factor, yielding an absolute Walsh coefficient equal to its cardinality (16 or32), while the other factor coefficient is zero by the exact tiling Fourier identity. Extending λ to ambient group gives corresponding W_A magnitude16 or32. The former adds a maximal-Walsh character outside T (it restricts nontrivially to H), the latter contradicts |W_A|≤16. Both impossible, so factors full rank. The published no-full-rank-tiling theorem in dimension9 gives contradiction.

The same prior theorem in H dimension8 immediately excludes rank2 profile (16,16,16,0), because each pair of occupied fibers tiles H and both have full affine rank8 by identical reasoning. Section 6 remains an independent elementary/computational proof for that restricted case.

Rank zero (no |W|16), rank2 profile (24,8,8,8), rank3 cases remain. The prior theorem is not enough to exclude rank-zero.
