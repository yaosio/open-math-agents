# Compact interface clauses: exact encoding and measured trade-off
Instead of materializing every incompatible union, share a signature variable for each actual pair of categories. A pair of selected words is fixed by choosing the first occupied slot of each category (or the first two for identical category). A fragment requiring a category multiplicity has the same exact necessary signature mask for any matching boundary words; occupancy thresholds are closed. Each transformed fragment imposes a conditional allowed set. Per pair, the intersection must be nonempty.

Using feasible fragments of sizes 3–5 (370 normalized fragments), generated 218,268 placed rules across 22,464 category pairs in 38.35 s. Sample of 400 exact transformed rules independently replayed: none of the forbidden signatures could occur. Exhaustively enumerate minimal collections of distinct masks with empty intersection. They all have size 2 or 3 in this finite library: 531,684 raw pairs, 334,680 triples, 785,316 unique explicit union clauses. This is the exact projection of the signature constraints onto occupancy variables. Larger masks are not represented by arbitrary pairwise incompatibilities alone.

- One-hot signature without occupancy gate: 305,946 clauses and 159,063 total vars.
- One-hot gated by actual occupancy: 428,238 clauses and 159,063 total vars.
- Binary signature with forbidden-assignment clauses: 289,746 clauses, 129,885 total vars (2.71x fewer clauses than 785,316 explicit).
- Same 173 fixed support candidates (materialized vs one-hot): identical outcomes, 17 UNSAT and 156 SAT; startup+solve 10.99s vs 85.94s. Compact ungated encoding is much slower.
- Same 30 fixed support candidates across explicit, gated and binary: identical outcomes 3 UNSAT, 27 SAT. Total times 2.99s, 3.60s, 3.36s. Smaller reduces model size, not observed CPU time. Keep explicit encoding for current search; useful compact alternative if memory dominates.

40 subsequent phase-3 unrestricted master cases all refuted, independently replayed each lifted occupancy-closed core in exact literal CSP; learned total 1,613,988. Not a proof of original upper bound and no 100-word code. Exact phase-3 manifest/log included; use corrected predecessor closure.
