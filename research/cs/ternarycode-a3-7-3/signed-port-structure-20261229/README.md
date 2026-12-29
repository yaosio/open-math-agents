# Signed-port subsets and high-degree shell structure

Original target: A_3(7,3)>=100. No solution yet. This checkpoint strengthens the previous low-root sign classification and structurally reduces high-degree profiles. All conclusions concern necessary restrictions or local shells, not a global decision.

## A general packing inequality

At a normalized root, its d distance-three words are triples on fourteen signed ports (two per coordinate). No pair of signed ports can occur twice. For a subset S of ports let M be the sum of its degrees and P the available pairs, namely choose(|S|,2) minus the number of complete coordinate pairs in S. If a triple contains a ports of S, then choose(a,2)>=a-1 and choose(a,2)>=2a-3, for a=0,1,2,3. Summation gives

    M <= d+P,        2M <= 3d+P.

In particular choose the seven majority ports (one per coordinate); P=21. In the low branch d=16, M<=34, so the sum of all seven minority sign counts is at least14. This eliminates ALL five previously capped local sign profiles at once. 64 of 112 profiles impossible, remaining 48 have independently checked weight-three shell witnesses with exactly the specified sign degrees. Four of the five became independently DRAT-verified during an additional bounded rerun; the fifth timed out and is excluded by the counting proof, not by the timeout. This argument also explains the prior (1,2,2,2,2,3;1) local UNSAT certificate.

The stronger subset bound works at any shell degree. A saturated port (degree6) meets every other coordinate's signed port exactly once, so each port of degree k must have at most 2k saturated ports on other coordinates. The unused pair graph is simple multipartite with even vertex degrees 12−2k and exactly84−3d edges. Thus ordinary Erdos-Gallai is another necessary condition.

Enumerate all unordered seven-coordinate pairs (a,b), 0<=a<=b<=6, total 3d, d=16..28, with at least one a+b>=8. There are542404 raw profiles. Majority bound leaves508030; saturated-port bound leaves109196; all-subset inequalities via exact dynamic programming leave57441; ordinary graphicality leaves57373. 89.4% of this profile space is excluded, not 89.4% of the full code search. An independent all-pair intersection-count relaxation gives the same count, not a further improvement. Results and C++ source included.

## Saturated marked coordinate and Steiner systems

For marked omission degree m, words with a fixed marked sign correspond to a matching on 12 other signed ports with underlying coordinate graph simple, maximum degree2. For m=12 both signs are saturated 2-factors, so the marked shells form 59 isometry classes, full-triple counts {0:29,1:10,2:11,3:4,4:3,6:2}. For m=11, split6+5, 617 classes. Independent literal Hamming checks for each generated gauge state. Exact residual triangle-cover tests of all59 m12 classes: 45 admit d28, six admit d27 but not28, eight exclude both. Any m12 with >=4 full triples implies root degree<=26. All are local statements.

For d=28 the occupied pair graph is all K_{2^7}. Add point infinity and seven blocks joining infinity to each of the opposite signed-port pairs to obtain a Steiner triple system STS(15). For d=27 the even unused graph has three edges, necessarily a triangle, which can be added as a single block to complete the STS even if that new block would violate literal code distance. Therefore enumerate the complete 80-type public STS(15) catalogue, with distinct point and optionally one deleted block not containing it, filter all literal distances, and quotient by the catalogue automorphism group. Every catalogue block list independently verified to contain each of the 105 pairs exactly once. Raw cases: d28 49, d27 1474. Exact automorphism enumeration by closure of partial point maps leaves31 and773 rooted isometry classes, respectively. No invalid shell restriction. Source: GAP Loops catalogue https://raw.githubusercontent.com/gap-packages/loops/master/data/steiner.tbl (credits Colbourn/Rosa, Triple Systems), SHA256 125a58f0dfa552821eefd5e4496d98cd31e8ec90d80d10e1746183a7b91fefe3. Catalogue count 80 is the published classical classification (Tonchev–Weishaar, https://doi.org/10.1016/S0378-3758(96)00071-7).

Simple candidate capacity and fractional clique LP did not close the degree28 shells in the pilot. Independent exact slice maximum computations give safe slice bounds; the strengthened LP pilot did not materially improve them. Targeted exact SAT extension search over the31 degree28 classes is underway, without claiming that caps mean impossible.

## Global exact search

The first high full-label 900-second run ended with status0, no witness; its partial DRAT trace is not a proof. Revised high model includes saturated-port, majority and rank inequalities and has started an 1800-second run. The older low full global run continues (900-second budget). Revised low model includes all64 local exclusions and two actual max-degree roots, not merely projected-degree selectors; generated but not yet started at checkpoint. All complete results must be independently validated before any claim or submission.
