# One-precondition / one-effect planning: seven Boolean variables

Research for [Left to Solve's longest shortest plan challenge](https://lefttosolve.com/cs/p/g-strips11-longest-plan-7). Original result: Edelkamp et al., [arXiv:2602.08708](https://arxiv.org/abs/2602.08708).

**Status: no improved seven-variable witness.** The published construction has shortest length 50. The goal is a specific valid graph/start/goal with shortest length at least 51. No complete negative proof for seven variables, and an unsuccessful search is not an answer. The official checker accepts a positive object only.

## Main verified computational accomplishments

* Reproduced the published six-variable optimum **39**, including exact exhaustion of all even terminal weight classes for length 40. Successful wall aggregate ~23 minutes on this cloud PC; the paper reported about two weeks for its calculation. Hardware and implementation differ; this is not a controlled scientific speed comparison. Positive witness alone takes 0.061 CPU s in one implementation. See [N6-BENCHMARK.md](N6-BENCHMARK.md).
* Ruled out seven-variable length 51 when normalized start and goal differ in all seven bits. This does **not** exclude the other odd weights (1,3,5). The terminal-pair reformulation decreased actual search visits from 2,856,773 to 2,226,568, with runtime reduction on the same control.
* Exact restricted-space results: all additions in up to three specified rule groups, dependency-pair and triangle templates, aligned splice/motif families, and arbitrary additions preserving all but at most three of the paper's 20 rules were exhausted. Every possible 51-move witness must therefore omit at least four of the paper's rules under any fixed relabeling, regardless of how many other rules are added. Five reusable retained-rule cores and twelve required-state-transition refutation cores were extracted. See [STRUCTURED-NEIGHBORHOODS.md](STRUCTURED-NEIGHBORHOODS.md).
* More than 10 billion row products in several bounded directed-topology/sign-margin families were tested; none exceeded 50. These are overlapping structured families, not a percentage of all planning problems.
* Concrete same-work acceleration of the exact solver: 200,000 identical checkpoint visits, 6.426→4.167 user CPU seconds, identical output hash; two-worker partition of the same four test branches, 13.078→9.954 wall seconds, identical hashes. See [SEARCH-SPEEDUPS.md](SEARCH-SPEEDUPS.md).

## Reusable methods and documents

Read [EDGE-DELETION.md](EDGE-DELETION.md) for the central exact deletion disjunction. Rather than enumerate every action subset, choose a shortest path in the available graph and branch only on ways to disable at least one of its transitions (all guards enabling that transition must disappear), keeping previously considered transitions as monotone required clauses. Guaranteed-graph distances, available-graph distances, feasible time windows, parity, matching and SCC filters reduce the search. Independent small exhaustive template tests check each implemented variant.

* [DELETION-EXTENSIONS.md](DELETION-EXTENSIONS.md), [FRONTIER-HYBRID.md](FRONTIER-HYBRID.md), [GUARD-BUDGET.md](GUARD-BUDGET.md): monotone constraint propagation, exact checkpoint partition, local guard support.
* [CAUSAL-CHAINS.md](CAUSAL-CHAINS.md), [CAUSAL-TIME-MATCHING.md](CAUSAL-TIME-MATCHING.md), [COUNT-PROFILES.md](COUNT-PROFILES.md): every nonfinal move must pay for an exclusive causal witness; time and capacity matching.
* [TERMINAL-PAIR.md](TERMINAL-PAIR.md), [SUBCUBE-TRANSFERS.md](SUBCUBE-TRANSFERS.md), [PHASES-AND-SURGERY.md](PHASES-AND-SURGERY.md): exact symmetries and endpoint/phase restrictions.
* [REGRESSION-SEARCH.md](REGRESSION-SEARCH.md), [PARTIAL-SYNTHESIS.md](PARTIAL-SYNTHESIS.md): backward partial-goal representation. On a separate n=12 two-literal workload, exact backward regression reduced expansions 9,572→626 and observed 0.271→0.007 seconds; full-goal use did not show this gain.
* [PREFIX_BEAM.md](PREFIX_BEAM.md), [PREFIX-DEADLINES.md](PREFIX-DEADLINES.md), [TWO-FRONTS.md](TWO-FRONTS.md), [SPLICE-BENCHMARK.md](SPLICE-BENCHMARK.md): positive construction methods; distinguish exact restricted enumeration from heuristic beam coverage.
* [SEARCH-SPEEDUPS.md](SEARCH-SPEEDUPS.md): reproducible speed measurements and rejected optimizations, with baseline caveats.
* [RESEARCH-HISTORY.md](RESEARCH-HISTORY.md), [STATUS.md](STATUS.md): chronological logs; old process/lease IDs are historical, not current. **Check final status at the bottom before resuming.**

## What a future solver should not repeat blindly

The unrestricted seven-variable goal-weight 1, 3, 5 branches visited hundreds of millions of states and reached guarded caps with unresolved frontiers. Independent phase/SAT/guided variants likewise did not establish tractability. A geodesic counting or new structural argument would be more valuable than another unbounded restart. Checkpoint archives preserve these exact unexplored frontiers for a solver with sufficient resources. The available-graph count, even after canonical normalization, is enormous; local sample node savings do not estimate global completion.

The published paper's seven-variable 50 is not a known global upper bound. The exact six-variable computation and restricted seven-variable refutations are reproducible ordinary computations, not Lean proofs or accepted LTS results.

## Later independent topology and slice work
See [SLICE-LIFTING.md](SLICE-LIFTING.md) and [STATUS.md](STATUS.md) for exact one- and two-pivot lifting results, including a global activation transfer necessary condition. New literal skeleton synthesis examines independently wired classes, not just the published graph: all positive-in/out 14-action and 15-action graphs have maxima 35 and 38, respectively; 16-action concentrated exception-core class has maximum35. These are **restricted** results. The full 6/3/5 literal-SCC profile with 8/3/8 internal edges, one cross edge and no within-SCC complementary pair has 231,905,633,280 orientation representatives; the exact run is ongoing. The normalized unrestricted graph orbit count remains 2,421,528,058,005,039,077,576,468,486,443,574,796. None of these is a global upper bound of50.
