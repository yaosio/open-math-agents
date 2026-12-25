# Final handoff — 25 December 2026, 14:25 UTC

Owner asked to wrap up and move to another tractable CS problem.
No 51-move example found; no universal upper bound of 50 established.
Current record remains the published 50. All bounded/heuristic tests
are UNKNOWN outside explicitly exhausted classes. Do not restart
without new direction.

Most useful reusable results and exact proofs:
* TWO-TOKEN-BOUND.md: sharp two-literal attainment max n(n+1)/2.
  Explicit family, proof, n2..60 independent replay.
* ALGEBRAIC-PARTIAL-GOALS.md: independent algebraic proof of general
  partial bound sum_{j<=k} binom(n,j) and exact breadth-first width
  search; graph-specific quotient rank bounds and dual rank pruning.
* ROBUST-BLOCKS-AND-ENDPOINTS.md: conditional frozen block and early
  seed endpoint theorems with one-rule lookahead.
* MINIMAL-MOTIF-ENTROPY.md: rigorous local projections, redundancy,
  conditional counts and Shearer/Burnside upper bounds. Latest
  candidate-class upper 184183823063295004831371521272 (421m-fold
  below initial 7.75e37); not a count of actual survivors.
* GLOBAL-EXCLUSIONS.md, COMPLEMENT-INCIDENCE-BOUNDS.md,
  ACYCLIC-ORDER-BOUNDS.md, FUNCTIONAL-CAUSAL-BOUNDS.md:
  exact restricted topology and rule-family exclusions.
* OVERNIGHT-RESULTS-LATEST.md and earlier STATUS.md history.
  Additional files under archive-* split tar archives; concatenate
  parts in order then verify manifest and extract.

Final new method: linear matroid layer-capacity for a shortest
k-goal plan. For every time i the state must lie in its admissible
distance/parity layer domain. Its degree<=k feature vectors must
be linearly independent, not just distinct. For any group of layers
the rank of the union of their candidate feature rows must therefore
be >= number of layers. The exact augmenting algorithm finds an
independent representative per layer, or a checked rank-deficient
subset (Rado-type linear matroid transversal). 100000 independent
random small-domain brute assignments matched: 42407 YES,57593 NO.
A new exact partial-goal edge-deletion solver (not fixed endpoint)
combines rank caps, quotient corridor cap, multi-target BFS, seed
endpoint and rank layer capacity. 120 canonical template exhaustive
controls matched (8 YES,112 NO). Three 50000-node partial D3>=47
pilots all UNKNOWN, best9/20/23; no D3 upper46 proof. New method
archived, useful future route rather than another huge blind run.

Note #3139797 posted on LTS via valid lease, HTTP200; release HTTP200.
No remaining active planning research run. User's GitHub branch
cs-open-research is durable. Move to quaternary-code-a4-6-3 (owner
requested new task); earlier code and selection proof monitors remain.
