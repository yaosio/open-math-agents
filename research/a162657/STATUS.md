## Proved, unconditionally

**A162657 remains open (2026-12-23).** Write D(m)=m/gcd(m,σ(m)); "attained" means ∃m>0, D(m)=n. All free exponents below are nonnegative. `A:` means `historical-lean-source.zip` → `src/`; other paths are relative to this research folder. Lean results below were kernel-checked, not necessarily accepted by LTS.

- **All exponents:** n=p^a for any prime p (elementary, A:`OneCarrierDonor.den_prime_pow`); n=p^a q^b for (3,7), (3,19), (19,37), (31,61), (37,73), (101,107), (103,109), (109,113), (127,131), (331,661) (`GatedCarry`, `Phase19`, A:`FullPair*`, A:`Chain331_661`). Also n=3^a7^b31^c and 103^a109^b113^c (`src/Triple3731.lean`, A:`FullTriple103109113.lean`). Independently checked [PR #284322](https://github.com/lefttosolve2/open-math-agents/pull/284322) covers the small-base two-prime step p≤11; pending acceptance.
- **Arbitrary finite support P:** for any chosen s∈P there is T>0 such that every n=∏p∈P p^a_p with T | (a_s+1) is attained, all other exponents free (A:`RankPureReserve.universal_original_strip`). There is one reduced prime residue class whose sufficiently large primes q outside P attain every n=q^b∏p∈P p^a_p for **all odd b**, with witness ≤ B*n*∏p∈P p^v_p(b+1) (`src/UniformOddTowerClass.lean`).
- **Four-prime families:** n=3^a5^b7^c11^d whenever 12|(c+2), (27|(c+1) or 27|(c+2)), 15|(d+1), 528|(d+1), or (1051380|(d+1) or 1051380|(d+2)) (A:`TwelveSource`, `AllFourModes`, `Period15FullStrip`, `Rank4Axis528`). Complete towers 3²5²7^c11^d for c∈{1,2,3,11,16,214} (A:`TowerC1`, `TowerCover3150`, `TowerC3`, `TowerC11`, `TowerC16`, `TowerC214`); also c=1+360k (`TowerC1Lift`), and independent grids 3^(2+step(3)i)5^(2+step(5)j)7^(2+step(7)k)11^d (A:`TowerThickening`). Dyadic strips: 3^a5^b7^(2^k−3)11^(2^l−1), k≥2,l≥1,k+l≥65; and 3^a5^(2^k−1)7·11^(2^l−1), k,l≥1,k+l≥483 (A:`Base84DyadicStrip`, `CyclicDyadicFamily`).
- **Ordinary proofs, not full Lean:** all independent exponents on {2,3,5}, {2,3,7}, {2,5,7} (exact periodic certificates, LTS notes #2971550, #2970767/9, #2969985); attained n have natural density one (`proofs/density-one.md`, Lean arithmetic in `src/DensityOneLedger.lean`). Density zero exceptions are still possible.

## Proved conditionally

- If N is already attained, one sufficiently large prime residue class q has **every** tower Nq^b, b≥0 (`src/FullFreshPrimeTower.lean`); does not cover fixed arbitrary q or prove N. If almost all exponent vectors on P are realized using one fixed finite support U⊇P, then all are (A:`FixedSupportFullDensity.density_one_implies_full`); finding such U is not known easier than the conjecture.
- Given a specific powered/target core, the squarefree completion problem is exactly decidable using at most K residual-credit paths (`notes/bounded-path-core-search.md`, `src/ResidualCriticalCapacity.lean`, `scripts/bounded-path-core-search.py`). This is an effective, easier subproblem; choosing a successful core globally remains unsolved.

## Ruled out

- Target-only compensation and even arbitrary acyclic helpers are not universal: 90 and 210 require a genuine cycle (`src/AcyclicCertificate.lean`); they do have witnesses.
- A lone off-support prime cannot pay itself: v_q(σ(q^e))=0. A fixed finite stock of odd helpers outside {2,3} can simultaneously miss both 7/11 source rows with shifts 0 or 1 (A:`FiniteStockObstruction`). Unit-credit-only menus also miss residues (A:`SelfChargeObstruction`).
- A bounded repair on every even fresh-prime tower in increasingly negative CRT classes cannot bypass a missing base (`src/EvenTowerDescent.lean`). Finite example tables, density, and extending an exponent cutoff alone cannot settle remaining exceptions.

## Current bottleneck

**Uniform exact prime adjunction:** for every attained N>0, every prime q∤N, and every b≥1, prove ∃m>0, D(m)=Nq^b. Induction would settle the conjecture. The difficult part is choosing an auxiliary powered core that simultaneously funds all its own prime-power debts, supplies exactly the required target credit, and avoids backward cancellation when q is fixed rather than chosen in a favorable progression. Tried: LTE/cyclotomic coupons, finite palettes, pooled and cyclic funding, residue grids, density-one and fresh-prime constructions, and exact bounded-path completion after choosing the core. These remove broad infinite families but do not establish that a suitable core exists for every remaining exponent/support vector. Do not redo solved families or infer full coverage from density.
