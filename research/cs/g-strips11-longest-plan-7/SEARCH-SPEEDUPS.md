# Exact search speedups, identical output benchmarks (Dec 25, 2026)

Hardware: AMD EPYC 9V74 80-Core model as exposed by /proc/cpuinfo, nine logical CPUs available to the cloud task; GCC 14.2.0. Single-worker user CPU timings below, shared workload may vary. Native builds use `g++ -O3 -std=c++17 -march=native -flto`. Native is an optional hardware-specific compilation optimization, not a mathematical change.

## Profile and improvements
The combined search on the full seven-variable all-ones goal, exact target51, visited 2,856,773 nodes. Profiled time 98.38s, of which window filtering 35.50s and waypoint filtering 42.41s. The following changes preserve the mathematical pruning and, on this control, the entire search tree.

1. **Lazy guard unions.** Store possible source-state bitsets for every layer/effect. For a required OR clause over an interval, union the source bitsets first, then inspect the effect's available guards only once. This follows from distributivity of set union: a guard occurs in the union iff true at at least one possible source. Avoid computing every guard union eagerly.
2. **Sparse-table interval OR.** A 14-bit mask of possibly true literals at each layer suffices. Both signs of a coordinate occurring in a range means that coordinate might vary. Idempotent range OR supports constant-time interval queries via two overlapping power-of-two blocks; the number of varying coordinates is a single popcount.
3. **All-different support by one SCC pass.** In the alternating right-vertex graph of a full matching, assigned r has an edge to every candidate v for its layer. Candidate v is supported iff it reaches an unmatched right vertex (alternating path), or it can reach r (alternating cycle). Since r->v already exists, the second condition is exactly same strongly connected component. Compute reverse reachability to free vertices once, then SCCs on the residual graph, instead of a reverse BFS for every matched vertex. Choose a free candidate first during augmenting-path search. The matching choice does not affect the set of supported edges. 20,000 random domain controls, including 1,457,829 explicitly forced-edge comparisons, all agree with the prior implementation.
4. **Deadline buckets.** Earliest-deadline interval matching uses one priority bitset of active nonempty deadline buckets for each parity. Insert every vertex once, take the smallest eligible deadline and smallest vertex in it, mask expired deadline buckets. This is the same greedy order without scanning all eligible vertices.
5. **Layer-indexed shortest-path DP.** Build bitsets of vertices at each BFS distance once. Process only the vertices at each layer instead of scanning every vertex at every distance. Order within each layer is unchanged.
6. **Monotone phase matrix reuse.** For the phase upper-bound DP, compute shared forward available/guaranteed restricted distance matrices, use their transposes for the reverse DP, and restrict endpoints to the necessary length-L available corridor. Internal BFS still uses the whole phase. This preserves valid bounds; 598 actual-graph controls covering 18,024 shortest-corridor vertices passed. The ordinary solver controls also passed.

All variants passed 120 independent exhaustive-subset controls. Some other proposed pruning rules (local four-step blocks, conditional fixed-anchor chord unions, midpoint/endpoint branching, binary strong branching) were tested but did not give a net runtime gain on the calibration; no claim of improvement for those.

## Apples-to-apples timings

| Exact same input and visited nodes | Before CPU s | After CPU s | Result |
|---|---:|---:|---|
| Full n7, goal127, exact length51, 2,856,773 visits, generic profile vs optimized native | 97.481 | 60.683 | Both exhausted; 37.7% less CPU, includes compiler/profile difference |
| Same n7 case, both native builds | 90.127 | 60.683 | Both exhausted; 32.7% less CPU |
| Actual global n7 goal7 pending frontier, first 200,000 visits, generic combined vs optimized native | 6.426 | 4.364 | 32.1% less CPU; checkpoint SHA256 identical b2194d869bd506f4c48e73ece2d74103dece568c4359bccf800535f1af92c972 |
| Actual 3-monotone n7 goal7 frontier, first 100,000 visits, generic old vs optimized phase/native | 8.448 | 6.165 | 27.0% less CPU; checkpoint SHA256 identical 4f0121b1b4ec28816cea9b5cda1bcc0c2ebbaeb3d0a321a074157dea58c4de49 |

Intermediate n7 goal127 generic user CPU: lazy guard unions 80.440s; sparse interval 76.449s; SCC matching 65.635s; deadline buckets 63.295s; layer DP 64.483s (minor fluctuation, smaller n6 test benefits). Folded truth/byte-distance variant slower here (65.067s), bounded corridor variant 66.637s. Use edge_delete_layerdp.cpp native for production, edge_delete_monotone_fast.cpp for monotone portfolio, edge_delete_multiguide_fast.cpp for guided portfolio. Checkpoints are compatible because the constraints and exact partition semantics are unchanged.

Reproduce the checkpoint comparisons by copying the immutable saved input checkpoint into two different run files, invoking baseline and optimized with same target/goal/limit, and comparing resulting files. Never run a benchmark checkpoint as a production continuation if the original branch is already active. The benchmark is not a proof that all 7-variable cases are excluded.
