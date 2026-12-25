# Coordinate projection: implicit recoloring and contradiction-witness search

For a binary one-asymmetric-error-correcting code, two words conflict when both directional differences have size <=1. Remove one coordinate. Every code projects injectively: two full words with the same residual differ by at most one bit and conflict. Thus a code is a subset R of the residual cube, with one free color b in {0,1} per residual.

For distinct residuals x,y:
* If max directional difference >=2, all colors are compatible.
* If both directional differences equal1 (same-weight one-for-one swap), their added bits must differ.
* If x is an immediate subset of y (one directional difference0 and the other1), x must receive 0 and y 1.
These are necessary and sufficient by direct inspection of the directional distances. Feasibility of R is therefore exactly bipartiteness of its swap graph plus consistent fixed-color pins induced by containment edges. Free components can flip without searching their individual color assignments.

## Exact bounded exchange
When inserting a residual x with proposed color b into a selected old residual set R, each swap neighbor demands opposite color and each containment neighbor pins both endpoint colors. Inconsistency is witnessed by either a single wrongly oriented containment neighbor, a swap path joining two incompatible demands, or a swap path connecting a demand to an old containment pin (including both pinned edge endpoints). Any successful deletion set must hit each such concrete contradiction support; if every vertex of the path survives, its parity/pin contradiction persists. Enumerate minimal hitting sets of these supports up to deletion budget K for each x,b. The two colors are alternatives.

A 199-code with exactly K deletions from old 198 projected residuals and no reinsertions must insert K+1 previously absent residuals. Hence its deletion set U contains one of the necessary supports for at least K+1 distinct candidates. Instead of enumerating C(198,K), build unions of supports only when a new candidate is enabled. If a partial support union enables K+1 candidates, test all K-element supersets; unneeded extra removals are allowed. Completeness: for any valid U, starting with empty set, if fewer than K+1 candidates enabled choose a still-unenabled candidate belonging to the valid solution and its minimal support inside U. The union strictly increases and stays inside U. Eventually the threshold is reached; U is one of the tested completions. Counting a candidate only once matters. Check actual induced feasibility after deletion, then incremental joint insertion. Excluding reinserted old residuals is justified for minimal-size improving exchanges, and the smaller budgets have separately been ruled out.

The initial supports are necessary only. A stronger variant rebuilds the induced selected graph when the initial support conditions are all satisfied. If x,b is still infeasible, extract a new actual contradiction path and branch on one of its still-present vertices. A feasible support is recorded only when all parity/pin requirements are satisfied. This enumerates exact minimal individual-insertion repair supports up to K. The shared joint insertion step can use rollback parity union-find; every new vertex imposes only incident edge constraints, avoiding full graph reconstruction.

## Measured exact bounded results (same original MIPLIB baseline)
* Ordinary recolor check, coordinate0, 19,503 two-deletion sets: 0.763 s.
* Necessary supports, coord0, 1,274,196 three-deletion sets ->244 final checks, 0.285 s.
* Witness-union threshold search, coord5, 62,117,055 four-deletion sets ->2,299 final checks, 0.122 s (earlier sparse-superset method 1.56 s).
* Coord5, 2,410,141,734 five-deletion sets ->90,139 threshold checks, 3.017 s.
* Coord5, 77,526,225,777 six-deletion sets ->1,044,648 threshold checks, 43.10 s; rollback variant 35.41 s. Exact-support refinement 849,583 checks, 38.27 s. No gain. These are bounded neighborhoods of one projected code, NOT global proof.
* 10,000 random four-deletion sets independently checked: every actually feasible single insertion satisfies the necessary witness filter.

Reproduction:
    g++ -O3 -march=native -std=c++17 recolor_union.cpp -o recolor_union
    ./recolor_union 5 6 5000000
Compile variants analogously; rollback variants need rollback_recolor.h. Base file baseline-198.txt. Cap or timeout means UNKNOWN.

## Several deleted bits
For m projected-out coordinates, each residual group has an independent suffix configuration of size at most alpha(m). Distinct groups with residual directional differences >=2 are automatically compatible. Otherwise suffix pair compatibility depends only on those two residual directional differences. Enumerate all suffix independent sets, use domains of allowed group configurations, and require pairwise compatibility. The baseline projected group multiplicities are known; a bounded neighborhood permits K occurrence deletions and K+1 additions over groups (all suffix choices free). This is an exact SAT encoding of a projected-multiplicity neighborhood, not generic unconditioned full graph SAT. Two-bit projections: eight tested coordinate pairs, K=0,1,2 all solver UNSAT. Three-bit tested K=0,1 solver UNSAT; K=2 unknown under budget. Four-bit tests to date unknown.

For K=0 a stronger baseline filter follows: deleting the extra word from any improved code gives a baseline-multiplicity configuration. Thus every other group's pattern must survive any sound baseline consistency pruning, and every one-word-deleted subpattern of the extra group must survive too. This lets one propagate fixed-count domains much more strongly than simply allowing all groups an optional extra before SAT.

## Related searches
8 million matching-optimized half-code local moves across four starting splits: best 198. Recombination of 347 different parent halves, 10 million pairs, no gain; quick greedy matching lower bound rejected every potentially large combination before full augmentation (about 3.9s). Large 112-word half seeds reached only 187-191 under bounded matching-biased local walk. These are heuristics. Fixed optimal block configurations: three sampled signatures per block; all nine exact residual subproblems have upper 66, hence total198. Recolor projection changes the search representation and jointly optimizes color choices, rather than repeating these fixed-color heuristics.
