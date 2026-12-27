# Independent audit of the two A48 exclusions

Status: ordinary mathematical proofs with exact finite certificates and
some published classification/code bounds, not a kernel-checked Lean proof.
No outright gap was found by this audit. Since A48 is a 48-point
difference basis (47 columns), its exclusion together with prior A46/A47
exclusions establishes l_2(10,2)≥48, not optimality of the 50-column record.

## Shared prerequisites audited

- No full affine 4-flat: the quotient Schur-triple argument reduces to
  the 16-subspace +32-point graph +2-extras architecture, which was
  previously proved impossible in all cases. Any smaller basis can be
  augmented to 50 points, so the exclusion applies to A48.
- A48 max pair multiplicity≤9: checked the norm argument and its tiny
  exact arithmetic table in `quotient-norm-filters.py`.
- A48 17/31 split exclusion: both fibre sizes odd; convolution excess
  mass15. Mod-2 convolution of the smaller side with excess must have
  support complement of the larger side, requiring 17·15≥512−31,
  impossible. (The identity works also when both fibre sizes odd.)
- Maximal Walsh subspace T consists of chars annihilating all excess,
  because W²=46+2 ehat, excess mass105, and |W|=16 iff ehat=105.
  Thus every quotient cross-fibre sum outside T^perp is represented
  exactly once. Verified rank≥6 counting, rank5 occupancy and APN
  derivative/discriminant arguments, rank4 three cases, rank2
  geometry, and rank3 two cases, with references to prior exact
  subspace/tiling arguments. The primary Östergård–Vardy paper
  (DOI 10.1137/S0895480104435804) explicitly resolves dimension9
  and gives full-rank binary tiling existence iff n≥10; its use
  for rank1 and one rank2 case is valid.
- Excluding 18/30 after no |W|16: all zero-XOR and common/noncommon
  XOR parity branches checked, projected I^4 Reed–Muller support
  claim, affine weighted rank/partition bounds, rank6 exterior
  multiplication kernel and degree2 augmentation identity checked.
  In independent XOR case, the only two all-even f profiles are
  normalized affine circuits with one point outside; one factor must
  become doubly-even after common translation. Fourier product on
  nonzero frequencies and Parseval give the LP constraints used.
- Replayed:
  `verify_18_30_partitions.py`,
  `verify_18_30_projected_even.py` (all 12 exact Farkas rays),
  `agent_rank3_maximal_walsh.py`,
  `agent_rank2_threeplanes_check.py`,
  `agent_weight2_walsh_bound.py`,
  `agent_max_walsh_rank.py` — all assertions passed in ~3 seconds.
  Independent regeneration of four-direction 8-point transversals
  returned 12 normalized sets, all with 7 nonzero differences.

Consequently any remaining A48 has every nontrivial |W|≤10.
Its affine evaluation code is length48, dimension11 (basis A
affinely spans the ambient space, otherwise missing a coset),
minimum distance≥19. Grassl's table
https://www.codetables.de/BKLC/BKLC.php?k=11&n=48&q=2
gives upper19 (cites Jaffe 1996); hence a 19/29 cut exists and
the XOR of A is nonzero. This use of the external result is
valid; the authoritative table was verified, but the old
underlying Jaffe draft has not been independently re-proved.

## Direct 19/29 route

Normalize the XOR centroids of both odd-size cosets to zero
by independent translations in the common 9-space; such
translations are an affine automorphism of the full space.
The global XOR then lies in the split direction. For every
nonzero character of the 9-space, fibre Walsh x≡19=3 mod4
and y≡29=1 mod4, with |x|+|y|≤10 and z=xy is the Fourier
coefficient of cross excess e (total39). The 15 signed types
in the certificate code are exactly all possibilities.
Since max multiplicity≤9, e(q)≤8. Mod2 convolving the size19
odd-side indicator with e gives the complement of the size29
side, of size483, forcing odd support ≥ceil(483/19)=26;
because mass39 is odd it is ≥27. Independent exact partition
enumeration of39 with cap8 and odd-support≥27 confirms max
Σe(q)^2=123 (partition 7,7,1^25).

On the even-character subgroup (annihilator of global XOR),
the full Walsh is x+y, possible 0,±4,±8. Write x4 for the
number of abs4 (nonzero chars); with t=m_A(σ)≥1, projection
Parseval gives x4+4x8=1392+64t, and x4+x8≤511, hence
3x4≤652−64t. The parity q=w/2 mod2 of the half-weight is
a Boolean quadratic on9 bits with constant zero. Its possible
weights below the bound are 0,128,192: quadratic rank formula
gives 256 or 256±2^(8−r) at polarization rank2r, or weights
0,256 for linear. Thus x4=192 forces t=1, x4=128 forces t≤4,
and x4=0 allows t≤9. In centroid normalization e(0)=t−1.

For x4=0 and192:
- all 40 possible origins and t cases covered (36+4).
- Construct evaluation code with three coordinate blocks:
  size19 fibre columns, size29 fibre columns, and multiset
  of repeated e directions length39. Same 9-bit message
  evaluates all three. The nonnegative integer dual split
  enumerator implies the Krawtchouk inequalities in certificates.
- Equality rows are exact first and second Walsh moments,
  count511, and x4. The extra inequality is the e² bound
  via Parseval. Farkas multipliers are nonnegative for inequalities,
  arbitrary for equalities; all resulting type coefficients≥0
  and strict negative constants prove infeasibility.
- Independently rebuilt all constraint rows from scratch in
  `audit_split19_exact.py`; all40 certificates pass exactly
  using only Python stdlib (~0.06s). Also verified every degree
  and all case keys, without reusing the generating solver or
  the original replay.

For x4=128:
- Polarization rank2, radical R dimension7, with a unique affine
  R-coset q=1. Its annihilator K in ambient dimension10 has
  dimension3. In quotient by K (128 cells), signed fibre sums F
  on the anisotropic character coset have flat Walsh magnitude4,
  so ∑F²=16; F(q)≡n(q) mod2 implies ≤16 odd n.
- On R itself only nontrivial 0 or±8 occur. If z counts the ±8,
  Parseval gives Σn²=18+z/2≤81.5; even since Σn=48, hence≤80.
  The inequality n²≥2n−(n mod2) gives ≥96−16=80. Equality
  forces exactly16 singletons and16 double fibres, z=124,
  and all doubles have F=0 (the 16 singles exhaust F² energy).
- Three nontrivial R chars have Walsh zero. For every nonzero
  quotient difference d the cross-fibre pair number is
  (35−sum_zero_chars χ(d))/4. Integrality forces 8 or9.
  Need to cover all8 lifts, so at most one wasted pair.
- Double directions are among the four nonzero K-vectors on
  which the chosen extension λ evaluates1 (F=0). Two doubles
  share a direction by pigeonhole, producing four pairs with
  only two distinct sums. At least two wasted pairs in that
  quotient difference, contradiction.

This closes all three possible quadratic weights and rules out A48.

## Independent alternative 20/28 route

The even-weight subcode of the affine evaluation code has
dimension10 since the centroid is nonzero; min weight≥20.
Grassl's table gives upper20 for [48,10]
(https://www.codetables.de/BKLC/BKLC.php?k=10&n=48&q=2),
hence a 20/28 cut. The two fibre XORs differ, span D of dimension1
or2. Project to Q=F2^9/D. The cross excess pushforward f has
mass48, nontriv Fourier values0,±16, because projected fibre
Walsh sums are multiples4 with absolute sum≤10. Consequently
its weighted affine evaluation code is triply even, length48,
dimension8 or9, contains all-one and min distance≥16.

Checked the primary complete classification by Betsumiya–Munemasa
(https://www.st.hirosaki-u.ac.jp/~betsumi/triply-even/,
doi:10.1112/jlms/jdr054). Author's database explicitly contains
all-one-containing triply even codes up to equivalence, reports
dimension8 count1910, dimension9 count1960 and supplies generator
matrices. Local compact source parses to exactly same 3870
dimension8/9 entries as full local source (all IDs complete).
No independent generation of the historical classification is
claimed; it is used as a published result.

The stronger energy proof requires only nullspace maximum quadratic
weight tmax vanishing on nonzero f Fourier support (including zero).
Each factor quadratic is w/2 mod2, q=0 gives abs4 at nonzero
frequencies, q=1 gives 0 or±8. Their union is exactly the zero
set of f Fourier. With M=2^dimQ,K=#nontrivial nonzero f hats,
energy and intersection constraints imply
(M/8)m_D≤3(tB+tT)+4K−5M+76≤6tmax+4K−5M+76.
For independent XORs use signed projection along a character odd on
both. Their fibre Walsh values are 2 mod4 with |x|+|y|≤10,
so (xy)^2=4(x²+y²−4). Orthogonality gives signed projection g
squared sum176+8(−m1−m2+m3)≥176−8m_D. Pointwise |g|≤f and
f²=18+2K => m_D≥ceil((79−K)/4). For rank1 use m_D≥0.

Independent run of `verify_20_28_triply_even.py` (~1s) checks
all3870 inputs, filters 191/107 min-distance candidates, excludes
all dimension8 and all but one dimension9. The remaining ID69
has K39, unique quadratic of weight192, next max144; energy
requires sum weights≥350, hence both quadratics must be that
same weight192, whose union is not216 as required.
Thus this alternate A48 proof also passes audit. Both routes rely
on the shared preceding conditional exclusions and published code
distance upper bound; the direct 19/29 route avoids the triply
even classification.
