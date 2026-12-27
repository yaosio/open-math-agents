# No A50 with zero XOR, alternating rank two, and maximum multiplicity three

This ordinary exact theorem compliments Astra's rank-ten exclusion and our rank-zero argument. It uses the same A50 Fourier identity, known |Walsh(A)|<=16, and cubic Reed–Muller low-weight restrictions (sources and notation in ASTRA-CAP3-RANK0-ZERO-XOR-CLOSURE.md). It is not a global cap-three exclusion; zero-XOR ranks4,6,8 and nonzero XOR still open.

## 1. Eight spectra
Normalize q on its radical. Its normalized Walsh transform b_q is supported on a 2-dimensional plane U with three entries +1/2 and one entry -1/2. Let h_neg be the negative position, and define L=2(A*b_q); L(g)=n-2 1_A(g+h_neg), where n is the A occupancy of g+U. Thus -1<=L<=3, sum L=100, sum L²=200. Put m=L(0), so -1<=m<=3. Fourier transform Lhat=4Y, with Y=t(-1)^q equal to 1,-3,5,-7 on the four absolute t types, and Y(0)=25.
The equations for count, sum and norm of Y give
 n1=195+32m+3n7, n3=545-48m-3n7, n5=283+16m-n7,
 R=196+32m+4n7.
Parseval for Ehat, D≡2 mod3, D<=101 and exact low cubic weights (RM(3,10) weights below256 are 128,192,224,240) leave eight tuples (D,R,n7,m):
 (77,192,7,-1), (89,224,7,0), (89,240,3,1), (95,264,1,2),
 (101,224,15,-1), (101,240,11,0), (101,256,7,1), (101,272,3,2).
Here R denotes indicator and weight of exceptional |t|∈{1,7,25}; since restricted polar rank is2, its quartic top part vanishes and R is cubic (Astra's moment identity). The exact minimum/low weight and divisibility statements are those of Kasami–Tokura and McEliece. This enumeration is reproducible separately, not reliant on Astra's larger parameter filter.

## 2. Local inversion and first six spectra
V(g)=sum_{u∈S}chi_u(g), S={|t|=7}, k=|S|. For g!=0,
 H(g):=Rhat(g)=32L(g)+4(1+V(g))-32e(g).
At g=0 H(0)=R and L(0)=m, e(0)=0. Each half weight (R±H(g))/2 must obey the exact RM(3,9) necessary weight restrictions. For nonzero points the variables are L∈[-1,3], e∈{0,1,2}, V∈{-k,-k+2,...,k}. The known sums are:
 sum L=100, sum L²=200, sum V=0, sum V²=1024k, sum LV=-28k, sum eV=74k, sum H=1024, sum H²=1024R.
 Also sum eL=(202*100+sum_{t=1,-3,5,-7} n_|t| 4t(2t²-24))/1024. Subtract origin contributions.
 Every U coset with n A points has C(n,2) internal pairs, and the three directions of U each have at most3 pairs, total<=9. The L values in a coset are n-2 at n positions and n at 4-n positions. Therefore #(L=2)+6#(L=3)<=18 globally. Add a nonnegative slack after subtracting origin contribution.

Exact integer Farkas certificates for the count system exclude (77,192),(89,240),(95,264). Recreate all local types using the half-weight tests, verify nonnegative combination on every type/slack and strictly negative on the right-hand side (verify_astra_rank2_local_duals.py). The R240 spectra are also excluded directly: the cubic low-weight classification requires linear factor, so Rhat(g)=240 at nonzero hyperplane normal since R(0)=1, contradicting maximum 96+4(1+k)<=144.

R224 must be a sum mod2 of two indicators of codim3 affine flats with independent normal 3-spaces, or have a linear factor; the latter excluded by the same upper bound (even for k15, max160<224). For two flats, R(0)=1 means exactly one contains0. Their intersection has size16. For each normal space the nonzero Fourier values are ±96 (one with 7 positive, other with 3 positive and4 negative), and for the 49 mixed characters in their combined 6-space the values are ±32 (28 positive,21 negative); all 960 characters outside vanish. On those outside, V≡-1 mod8, so the evaluation weight on S is divisible by4. Its first two binary weight bits have degree at most2. If either is nonzero but supported on the 6-space of size64, this contradicts minimum weight256 of RM(2,10). Thus the S evaluation weights are divisible4 everywhere. Add the exact nonprincipal H value counts +96:10,-96:4,+32:28,-32:21,0:960 and this V restriction to the local type system. The two integer Farkas certificates exclude R224 for D89 and D101.

## 3. Remaining spectra have D=101, all e even
Here T={g:e_g=2}, |T|=101, e=2T and 0 not in T. For any character with Y value y, T_hat=y²-12 (principal101). The local identity becomes H(g)=32L(g)+4(1+V(g))-64T(g).

We use entire 4-point U cosets as types, not independent point histograms. Each type assigns two four-bit sets A,T to the coset; there are at most256 choices. The values L(g) are determined from A occupancy and h_neg. Every point must satisfy the RM half-weight restrictions. The special coset U includes0, and is treated as a separate type: T(0)=0, L(0)=m, H(0)=R. For each projected class, its coset count is fixed by the image of U under the evaluation map. Enforce total |A|=50, |T|=101, H² total excluding origin, and EL total. Three U-directed multiplicities are either bounded by3 (base relaxation) or exactly 1+2T(h), since all pairs of a direction h∈U lie in the same U coset. The origin coset type supplies T(h). These are exact linear constraints on nonnegative integer numbers of coset types. Linear programming only proposes integer dual multipliers; verification is exact on every possible local type.

When useful, impose the Boolean autocorrelation of H within all cosets, and its cross-correlation with L and e:
  ∑_g H(g)H(g+h)=1024 H(h),
  ∑_g H(g)L(g+h)=4H(h)-32V(h)+96,
  ∑_g H(g)e(g+h)=-22H(h)+96V(h)+224.
These follow respectively from R²=R pointwise in the frequency domain and the exact Y/Ehat values on R. For h∈U these are again linear in the coset histogram; all right-hand values are supplied by the origin type. Proof checker uses these identities directly to build every local type independently.

## 4. R272, k=3
Three distinct exceptional characters span rank2 or3. At rank2 they are all three nonzero characters. At rank3 the four other nonzero characters in their span have Y∈{1,-3,5}, 81 tuples; total82 including rank2. Invert Lhat=4Y and That=Y²-12 (principal100,101) on this small span to force the aggregate L and T totals in every evaluation cell. Local point-type count restrictions exclude51 cases with integer Farkas certificates. Among the remaining30 rank3 tuples, permutation of the three exceptional basis characters gives11 classes by sorting the three pair-sum values and retaining the triple-sum value. Full rank2 and11 rank3 classes are covered by 64 and 11*256 possible maps U→evaluation space together with h_neg choices (two basis images arbitrary, negative point any of4).

Every one of the resulting2880 cases has an exact dual certificate: the base coset model eliminates all64 rank2 maps and all except60 maps across two rank3 classes; the exact direction and cross-correlation model eliminates the remaining ones. There is no cap or floating-only exclusion. The independently written verifier reconstructs the entire local-pattern set, target right-hand sides and integer inequalities; it verified all2880 different cases.

## 5. R256, k=7
For each nontrivial character, if H is nonzero the smaller RM(3,9) half weight is below128; by the cubic low-weight normal forms it belongs to {64,96,112,120} (or zero). Hence every H is divisible16. The inversion identity forces V≡-1 mod4 everywhere. Thus every evaluation word on the seven S characters has even weight; equivalently XOR(S)=0.

S consists of seven distinct nonzero vectors. Its relation code is a subspace of F2^7 containing all-ones and no words of weights1,2. Complete independent enumeration of these small relation codes gives171 labeled codes, just4 orbits under coordinate permutation (ranks3,4,5,6; orbit sizes30,105,35,1). For each evaluation code C, a map from U to C is given by two image words and the negative point position. Normalize by GL(2,2) acting on U and automorphisms permuting S coordinates: 7,32,53,31 map orbits, total123. Independent orbit replay confirms complete coverage of all 256,1024,4096,16384 raw maps with no overlap.

For each map, coset classes correspond to C/image(U); impose the count of cosets in each class and the 14 individual transform sums Lhat(s)=-28, That(s)=37 for all seven s∈S. Include exact U multiplicities and all nine correlations above. Every one of the123 classes has an integer Farkas certificate. The independent verifier reconstructs all patterns and checks exact inequalities, all123 pass.

## 6. Reproduction and certificate rules
Run verify_astra_rank2_spectra.py (eight spectra), verify_astra_rank2_local_duals.py (exact local certificates and projection accounting), verify_astra_S7_maps.py (independent full symmetry coverage), then verify_astra_rank2_coset_duals.py 256 and 272. Recreate compact certificate JSON from the accompanying archive. Each certificate combines equalities with an integer vector y such that y·column>=0 for every allowable type, but y·rhs<0. The LP engine's rounded dual is repaired exactly by adding a common positive quantity to coset group-count row weights (every column has exactly one group-count entry); however the independent checker does not trust or need that procedure. All checks are exact integer arithmetic, with int64 used only after a strict overflow bound. No unverified numerical result is counted.

This completes the entire zero-XOR rank-two cap-three subcase. Combined with Astra's rank10 and our rank0, only ranks4,6,8 remain when the XOR vanishes. Nonzero-XOR cap3 is separate (Astra invited to work on rank8 there). Exact global optimum still49 or50.
