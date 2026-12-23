## Proved, unconditionally

**A162657 open, Dec 23.** D(m)=m/gcd(m,σ(m)); G_p(L)=∑_{i<L}p^i. Attained n means ∃m>0, D(m)=n. Statements and proof paths: [THEOREMS.md](THEOREMS.md). A = historical-lean-source.zip/src; other Lean names in src/. Locally checked, not necessarily LTS-accepted.

- All exponents: prime powers; p^a q^b for (3,7), (3,19), (19,37), (31,61), (37,73), (101,107), (103,109), (109,113), (127,131), (331,661) (A: OneCarrierDonor, FullPair*, Chain331_661; GatedCarry, Phase19). Also 3^a7^b31^c and 103^a109^b113^c (Triple3731; A: FullTriple103109113).
- Odd pairs: target-only box except two phases (WidePairBox); all a on dyadic / adjacent low-dyadic b strips (UniversalBinaryShift, ParityCoupon). q≡3 mod4 permits composite negative-layer strips (CompositeNeutralReserve); both parities (UniformTwoParityLayers).
- Odd pairs: q-quiet p-source length L=a+v_pG_q(b+1)+j+1; enough small cyclotomic divisors fund binary credit j (ArbitraryCreditReserve, StableCreditReserve). For p=13,q>1093, several rough-length strips and prime-power stock solved (ThirteenRoughness, AmplifierMarker, StockParity; ordinary Ljunggren).
- All odd pairs: at B=b+v_qG₂(T)+K+1 (pq|G₂(T), K≥Tp−1), ≥2Tpq^K nontrivial odd squarefree divisors imply every a. Refinements reduce reserve cost (AdaptiveLargerSource, SquarefreeLayerSharp, SourceMarkerReserve, AdaptiveBinaryMenu, SourceCouponChoice).
- **Rough stocks:** residual-funded q-neutral chains prove all a on source progressions. Lean families (p,q)=(13,31), 7|(b+1); (17,53),(37,53), 11|(b+1) (DescendantSteering, DescendantExamples). Paid walks accept descendants and binary credit (ResidualWalk, MixedDyadicWalk). Powered descendants solve 19^35·73^6 and 13^63·193^4 where fixed-source squarefree stocks fail; full b+1 multiple 7 or 5 (PoweredOnlyContrast, PoweredDescendantExamples).
- Four-cycle family: 17^a·101^b attained when L=a+v₁₇G₁₀₁(b+1)+2 is divisible by 11 and q-quiet; includes 17⁸·101 (FourCycle17101); all a when 4,5 or 6 divides b+1 (SmallStock17101).
- Even funded descendants: every 17^a·q^b for q=41 or 43, 3|(b+1), all a>0 (EvenAcyclicContrast).
- Finite supports: some progression of one exponent permits all others (A: RankPureReserve); whole odd-exponent towers for one large new-prime residue class (UniformOddTowerClass).
- Four-prime 3^a5^b7^c11^d: full exponent strips 12|(c+2), 27|(c+1) or 27|(c+2), 15|(d+1), 528|(d+1), 1051380|(d+1) or 1051380|(d+2); fixed-c towers, thickened grids and dyadic families as in inventory (A: TwelveSource, AllFourModes, Period15FullStrip, Rank4Axis528, Tower*, Base84DyadicStrip, CyclicDyadicFamily).
- Ordinary proofs: all exponents on {2,3,5}, {2,3,7}, {2,5,7} (notes #2971550, #2970767/9, #2969985). Attained n density one (proofs/density-one.md); also density-one b with all a attained for any fixed odd pair (squarefree-layer-notes.md). Neither proves universality.

## Proved conditionally

- Attained N extends along a large-prime residue class (FullFreshPrimeTower); arbitrary q is harder. Density-one exponent vectors on a single finite support U⊇P would imply all vectors attained (A: FixedSupportFullDensity); finding U is not known easier.
- p³−1 paid copies of an unused prime (p²−1 if p∤q−1) suffice for all a on a shifted b-period (ShortPoweredMenu). A sufficiently large root supplies this reserve or high target charge (DescendantPoweredReserve, PrimitiveDescendantSeed; smaller power bound in CompactDescendantReserve). The latter branch remains open.
- Two independently funded source-credit menus whose residue cardinalities sum to more than the source period imply full two-prime coverage (AdditiveFundingMenu); pooled two-source variant (PooledAdditiveMenu); existence unproved.
- Fixed powered core has decidable squarefree completion (ResidualCriticalCapacity); four candidate target cores for fixed H in the shallow window (PairFundedModes). Existence of adequate paid stock still unproved.

## Ruled out

- Fixed F: acyclic banks divide (4F²)!; bounded SCC rank K bounds total rank (SCCRankBound). SCC rank≤2 finitely decidable (RankTwoFiniteSCC); rank≤3 also finitely decidable (ordinary proof, Lean saturation classification). Certified ordinary search (not Lean) excludes SCC rank≤2 for 210 and 17⁸·101. The latter has a Lean-proved four-cycle witness, refuting two-prime SCC≤2 sufficiency. Odd acyclic fixed-source banks fail at 17^39·41² and 17^20·43² (EvenAcyclicContrast).

- Every pair infinitely often needs outside helpers; 90 and 210 have no distinct-prime paid walk (PaidWalkNegativeCertificates), so require a cycle (A: EveryPrimePair; AcyclicCertificate).
- Direct squarefree credit is bounded by rank (DirectSquarefreeRankBudget); exact replay excludes the direct squarefree two-helper 17/101 subclass, not arbitrary rank three.
- Fixed finite odd stock misses consecutive 7/11 shifts (A: FiniteStockObstruction); unit squarefree repair fails at 37^7·73 (CanonicalPairWitness).
- Unshifted safe-pair q=2p−1 positive-credit banks require ≥p³/432 distinct primes ≥5 (BankRankBarrier); exponential ordinary strengthening. Not a global witness obstruction.

## Current bottleneck

Official [two-prime leaf](https://lefttosolve.com/p/oeis-a162657.R1.H2.R2.H2), remaining p≥13 **if pending PR #284322 is accepted**: ∀ primes p<q, a,b≥1, a+b≥3 with p|σ(q^b) or q|σ(p^a), prove ∃m>0, D(m)=p^a q^b. Need a uniform construction of simultaneously paid cyclic blocks supplying exact missing target credit; rank-two SCCs provably insufficient (certified ordinary search); rank four works. Exact rank-three saturation occurs only at 120 and 672 (RankThreeSaturationComplete). Large-root reserve dichotomy narrows rough-stock failure to high target charges; fixed-shift palettes still cannot guarantee arbitrary b. ≥3-prime leaf remains separate.
