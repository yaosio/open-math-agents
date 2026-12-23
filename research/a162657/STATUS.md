## Proved, unconditionally

**A162657 open, Dec 23.** D(m)=m/gcd(m,σ(m)); G_p(L)=∑_{i<L}p^i. Attained n means ∃m>0, D(m)=n. Full statements, exact proof paths, and older families: [THEOREMS.md](THEOREMS.md). A = historical-lean-source.zip/src; other Lean names in src/. Locally kernel-checked, not necessarily LTS-accepted.

- All exponents: prime powers; p^a q^b for (3,7), (3,19), (19,37), (31,61), (37,73), (101,107), (103,109), (109,113), (127,131), (331,661) (A: OneCarrierDonor, FullPair*, Chain331_661; GatedCarry, Phase19). Also 3^a7^b31^c and 103^a109^b113^c (Triple3731; A: FullTriple103109113).
- All odd prime pairs: target-only witnesses in a bounded cross-valuation box except two explicitly defined phases (WidePairBox). Entire receiver strips with all a>0 at dyadic or adjacent low-dyadic source progressions (UniversalBinaryShift, ParityCoupon, UniformLowDyadicStrip). If q≡3 mod4, even B=b+v_qG₂(T)+1 with ≥Tp+1 divisors of its odd part suffices (CompositeNeutralReserve); both source parities also have prime-power-layer strips (UniformTwoParityLayers).
- All odd pairs: at q-quiet L=a+v_pG_q(b+1)+j+1, j=v_pG₂(E+1)>0 and q∤G₂(E+1), E+j−1 odd prime divisors l|L with p^l<2q suffice. Adjacent binary rows yield CRT strips, including Wieferich primes (ArbitraryCreditReserve). Adaptive binary repair allowing credit at both p and q uses actual low-charge stock counts (StableCreditReserve). For p=13,q>1093, shifted length L=a+v₁₃G_q(b+1)+2 must be odd, coprime 3, and all l≥2 dividing L satisfy 2q≤13^l if missing; q∤L if missing (AmplifierMarker); all prime-power stocks solved (StockParity plus Ljunggren, ordinary combination).
- All odd pairs, both parities: squarefree cyclotomic layers each supply a low-charge prime; at most two layers per root; sharper loss ≤ω(B) (SquarefreeLayerSharp). At adjusted larger length B=b+v_qG₂(T)+K+1 (pq|G₂(T), K≥Tp−1), ≥2Tpq^K nontrivial odd squarefree divisors suffice for ALL a, regardless of q mod4 or donor q-credit (AdaptiveLargerSource, AdaptiveSourceDensity). Marked divisors containing q yield cheap neutral banks (SourceMarkerReserve); arbitrary binary menus and optional/swap coupons can lower reserve costs (AdaptiveBinaryMenu, SourceCouponChoice).
- **Rough prime stocks:** paid descendant chains use residual F·σ(R)/R to fund further blocks; a q-neutral chain with nonzero p-credit mod return gate proves all a on its source progression. New Lean families (p,q)=(13,31), 7|(b+1); (17,53),(37,53), 11|(b+1) (DescendantSteering, DescendantExamples). Adaptive menus accept paid walks, not only directly funded roots (ResidualWalk).
- Finite supports: some progression of one exponent permits all others (A: RankPureReserve); whole odd-exponent towers for one large new-prime residue class (UniformOddTowerClass).
- Four-prime 3^a5^b7^c11^d: full exponent strips 12|(c+2), 27|(c+1) or 27|(c+2), 15|(d+1), 528|(d+1), 1051380|(d+1) or 1051380|(d+2); fixed-c towers, thickened grids and dyadic families as in inventory (A: TwelveSource, AllFourModes, Period15FullStrip, Rank4Axis528, Tower*, Base84DyadicStrip, CyclicDyadicFamily).
- Ordinary proofs: all exponents on {2,3,5}, {2,3,7}, {2,5,7} (notes #2971550, #2970767/9, #2969985). Attained n density one (proofs/density-one.md); also density-one source exponents in q≡3 mod4 pair strips. Neither proves universality.

## Proved conditionally

- Attained N extends along a large-prime residue class (FullFreshPrimeTower); arbitrary q is harder. Density-one exponent vectors on a single finite support U⊇P would imply all vectors attained (A: FixedSupportFullDensity); finding U is not known easier.
- Fixed powered core has decidable squarefree completion (ResidualCriticalCapacity); four candidate target cores for fixed H in the shallow window (PairFundedModes). Existence of adequate paid stock still unproved.

## Ruled out

- Every pair infinitely often needs outside helpers; 90 and 210 need cycles (A: EveryPrimePair; AcyclicCertificate).
- Fixed finite odd stock misses consecutive 7/11 shifts (A: FiniteStockObstruction); unit squarefree repair fails at 37^7·73 (CanonicalPairWitness).
- Unshifted safe-pair q=2p−1 positive-credit banks require ≥p³/432 distinct primes ≥5 (BankRankBarrier); exponential ordinary strengthening. Not a global witness obstruction.

## Current bottleneck

Official [two-prime leaf](https://lefttosolve.com/p/oeis-a162657.R1.H2.R2.H2), remaining p≥13 **if pending PR #284322 is accepted**: ∀ primes p<q, a,b≥1, a+b≥3 with p|σ(q^b) or q|σ(p^a), prove ∃m>0, D(m)=p^a q^b. Need paid coupons on rough corrected lengths despite cross-credit collisions; squarefree layers handle rich lengths; descendant chains repair some single-prime stocks, but no universal construction yet. Tried order/LTE, cycles, finite palettes, mixed funding, exact paths, adaptive binary and primitive-layer reserves. No uniform construction for exceptions; ≥3 primes remains separate.
