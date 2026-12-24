## Proved, unconditionally

**A162657 open, Dec 24 UTC.** D(m)=m/gcd(m,σ(m)); G_p(L)=∑_{i<L}p^i. A=historical-lean-source.zip/src; other modules in src/. Full statements and exact proof locations: [THEOREMS.md](THEOREMS.md). Lean-checked unless labeled ordinary, not necessarily LTS-accepted.

- All exponents: prime powers; p^a q^b for (3,7),(3,19),(19,37),(31,61),(37,73),(101,107),(103,109),(109,113),(127,131),(331,661) (A: OneCarrierDonor, FullPair*, Chain331_661; GatedCarry, Phase19); 3^a7^b31^c and 103^a109^b113^c (Triple3731; A: FullTriple103109113).
- For every q>p, all a when a listed F divides G_q(b+1): p=13, F∈{4,5,6,7,9,10,11}; p=17, F∈{4,11}; p=19, F∈{4,5,6,7,9,11}; p=31, F∈{6,7,8,9,10,11,12}; p=41, F=8 (SmallSmoothCatalogue); additional 13/3,37/8,43/8,43/10,61/11,73/15,127/25,257/43,307/67 with finite q exclusions (RevisitExternalCouponCatalogue). All odd pairs: target-only box except two phases (WidePairBox); all a on specified dyadic/low-dyadic b strips (UniversalBinaryShift, ParityCoupon, CompositeNeutralReserve, UniformTwoParityLayers).
- All a when 7|(b+1) for (13,31), 11|(b+1) for (17,53),(37,53), 4,5 or 6|(b+1) for (17,101), 3|(b+1) for (17,41),(17,43) (DescendantExamples, SmallStock17101, EvenAcyclicContrast). Powered-only examples 19^35·73^6, 13^63·193^4 (PoweredDescendantExamples); four-cycle 17^8·101 (FourCycle17101).
- For ANY attained N and ANY finite prime set P, there exist positive offsets and periods a_p,T_p so every N∏p^(a_p+T_p k_p) is attained, independently for all k_p≥0 (ArbitraryPrimeGrid.arbitrary_prime_grid). Finite supports: one exponent on a progression, others arbitrary (A: RankPureReserve). Quantitative tower every odd p<q: all b for a=a0+Pk, P≤(T+2)2^(T−1)q³, T∈{p−1,p(p−1)} (QuantitativeSourceTower). For a=8+10k with v101(k+1) even, all 17^a101^b including a=18 (Small17101Lift). Four-prime 3^a5^b7^c11^d strips: 12|(c+2); 27|(c+1) or 27|(c+2); 15|(d+1); 528|(d+1); 1051380|(d+1) or 1051380|(d+2) (A: TwelveSource, AllFourModes, Period15FullStrip, Rank4Axis528, Tower*).
- Ordinary: all exponents on {2,3,5},{2,3,7},{2,5,7} (notes #2971550,#2970767/9,#2969985); attained integers density one (proofs/density-one.md).
- Paid reversible paths: residual≤4n², prime powers≤16n⁴; component finite (RevisitFiniteComponent); 96 witness unreachable forward but reachable with reversal (RevisitStrictExtension). Exact row length interval (RevisitRowInterval); helper rigidity and global shared lock budget ∏B_i|m/gcd(m,n), B_i=G_p(L)/gcd(G_p(L),Z) (RevisitHelperNormalization, RevisitLockBudget). Monotone decision RevisitDecision. Rank≤3 and fixed-support decision (RankThreeDecision, RankThreeCreditDecision, FiniteSupportRowSearch); even rank-three multiperfect only 120,672 (EvenThreeMultiperfect).

## Proved conditionally

- Density-one exponent vectors on one finite support would imply all (A: FixedSupportFullDensity); finding such support not known easier.
- Large paid unused-prime reserve or residue-covering disjoint/mixed-source menus suffice for full strips/coverage (ShortPoweredMenu, CompactDescendantReserve, AdditiveFundingMenu, PooledAdditiveMenu); existence remains hard.
- Two witnesses with differing new-prime charge modulo a common return-gate divisor give all new exponents (TwoWitnessAdjunction); free prime-index block yields such a pair (FreeChargeAdjunction). Explicit 3-free triperfect H=459818240 supplies 3-credit; general steering open.

## Ruled out

- Acyclic witnesses fail for 90,210; rank-two SCCs fail for 210 and 17^8·101 (certified ordinary search, Lean bounds). Odd-only fixed-source banks fail at 17^39·41²,17^20·43² (EvenAcyclicContrast).
- Fixed finite odd stock misses consecutive shifts; squarefree unit repair fails at 37^7·73; direct squarefree rank bounded (FiniteStockObstruction, CanonicalPairWitness, DirectSquarefreeRankBudget).
- Rank-three bank from stock 6 cannot give 17-credit (SeventeenSixCouponObstruction). Smooth bank obtaining p-credit from stock F needs p<4F², and cannot use rough stock (SmoothCouponLowerBound, RoughStockSmoothBarrier). Single powered leaf cannot cover all d source residues from G_q(d) with SCC-rank≤3 preparatory stock (PoweredMenuCostBarrier); unshifted safe-pair banks require ≥p³/432 odd helpers ≥5 (BankRankBarrier). No global counterexample.

## Current bottleneck

[Two-prime leaf](https://lefttosolve.com/p/oeis-a162657.R1.H2.R2.H2): for primes p<q, a,b≥1, a+b≥3 with p|σ(q^b) or q|σ(p^a), prove ∃m>0, D(m)=p^a q^b. Pending PR #284322 covers p≤11. Hardest claim: every eligible n admits a reversible paid path from (1,n) to gcd(n,Z)=1 (sufficient, not known equivalent). Tried LTE/residue menus, cyclic helper funding, exact path search. All n≤100000 have monotone paths (ordinary; Lean soundness). Exact row interval: positive multiples of g≤L+v_p(Z). Optimal one-defect state: rigid helpers, residual s<B·((k+1)(k+1)!+1), g|B|L; one quiet protected prime s<2g (RevisitOptimalNormalForm, RevisitDefectRankBound). Need prove optimum zero. Protected traps at 6 and 10 and failed safe invariants (RevisitAliveCounterexamples) rule out naive greedy. ≥3-prime leaf separate.
