# Capacity-two geometric packing (Dec 30)

An improvement over chain and separated-block witnesses. Find a set P of unpierced cells such that every descending line pierces at most 2 of them. Equivalently every triple contains a strict increasing pair or has determinant magnitude at least its maximum L1 edge length. Then ≥ceil(|P|/2) descending lines are required. This has a small exact verifier without SAT, floating point, or trace enumeration.

## Exact reproducible examples

1. n=12, 3 ascending actual lines y=(m/d)x+B/(2d) with (d,m,B)=(32,20,221),(32,15,108),(32,14,-39). These have no equality at any cell boundary incidence, by parity. 90 uncovered cells; ordinary longest strict chain 7, available descending lines p=7. All bad triples and the original scaled seven-point templates in separated weighted chains still give only 7 (18 scaled occurrences, 1496 box entries); a different local core can achieve 8. Our 15-point witness has 451 triples with comparable pairs and 4 remaining determinant-bad triples. Thus 8 descending lines are necessary. The certificate is in source/residual_packing.py.
2. Genuine n19,k6 rank-only survivor from previous checkpoint: 177 uncovered cells, chain height 10, budget p=11. A 24-point subset has all 2024 triples forbidden, imposing ≥12 descending lines. Thus a simple combinatorial certificate replaces a large anchored pair CNF for this witness. The ascending masks are in the anchor-cores proof bundle. Verify both examples via python source/residual_packing.py after extracting that bundle (or using local scratch-cache).

A fractional point-weight LP on the maximal descending trace catalog finds even stronger bounds for both examples: 8.36755 and 12.61835. Fractional optima are diagnostic; rationalized integer weights independently checked by exact catalog sums, 67/9 and 146/13 respectively, already suffice. Integer cap2 optimization finds 15 and 24 unit-weight cells respectively. Optimality of these packing sizes is not needed or claimed by the certificates.

## General transfer and stronger cuts

For any such pattern on a whole board, every selection of k ascending lines that extends to a p-descending cover must pierce at least |P|-2p distinct cells of P. This is a cardinality cut, stronger than a single hitting clause when the gap exceeds one (n19 gap 2). Positive integral axis scalings preserve comparable pairs and determinant obstructions, as do translations, transpose, and simultaneous reversal. The cut applies to all such embeddings, regardless of the choice of asc traces or reference anchors.

More general nonnegative integer weights with line capacity c give analogous exact weighted cuts. Under a tight p-chain W, every descending line must hit one anchor, so capacity can be checked only on strips through an anchor; any packing of >qp extra cells hit at most q per anchored line contradicts. Restricting to a contiguous anchor interval permits a Hall-style local bound q times interval length. This is a potential stronger general certificate, not an all-n theorem.

## Fast structured packing using flow

For any three consecutive levels b=x-y=d-1,d,d+1, a=x+y-N has alternating parity, and a descending line changes its snapped a by ±1 per adjacent b (strict residual <1 and slope ≤1). A line crossing all 3 thus gives a path of length two in the grid edges between adjacent levels. Conversely every such length-two path can be pierced by a descending line (choose λ=±1 for same step direction, λ=0 at a halfway intercept for opposite directions). So maximum cap2 subset on these three levels equals their uncovered count minus the minimum vertex cut from the first layer to the third, computed with vertex-split unit capacities. Code source/diagonal_capacity2.py verifies the returned set directly. On the above examples it returns 14 and 19, not enough to exclude them. The more general packing search succeeds; structured flow is useful but not sufficient.

For q+1 levels the path-cut construction is a safe certificate for capacity q even when not all abstract paths have straight-line realization. The general claim that every ascending arrangement leaves a sufficiently large cap2 packing remains open. The complete lower-bound conjecture remains open.

### Independent helper: limits of path-only methods

By Mirsky's theorem, if longest strict increasing chain has length ≤p, the residual partitions into p antichains. Each antichain in rotated coordinates has at most one point per b, satisfies |Δa|≤|Δb| for all pairs with correct parity, and extends to an arbitrary ±1 path by inserting steps. Consequently those p arbitrary paths already cover the residual. A capacity-q set constrained against arbitrary such paths necessarily has size ≤qp; the path-only approach cannot improve on chain height. Straight-line curvature across widely separated levels, as in the 15-point and 24-point exact triple certificates, is essential. This applies to all q and all n, rather than just the two test examples.

For three wider separated b-levels, fixed outer centers determine at most two potential middle centers of a feasible descending line: the middle snapped a differs by strictly less than 2 from the affine interpolation of outer snapped a's, and parity lattice spacing is 2. Check feasible triples by exact slope/intercept inequalities (or determinant oracle). This yields sparse curvature-aware 3-partite hypergraphs, though generic packing remains combinatorial.

Independent original weighted-template limitation and new local core replay: source/weighted_chain_counterexample.py. The seven-point subset {(0,5),(1,6),(2,1),(2,7),(4,2),(4,5),(4,7)} requires4 descending lines; the strictly separated chain {(5,8),(6,9),(7,10),(8,11)} requires another4. This explains how additional local core types may rescue weighted chains; not proof of sufficiency of all bounded local templates.
