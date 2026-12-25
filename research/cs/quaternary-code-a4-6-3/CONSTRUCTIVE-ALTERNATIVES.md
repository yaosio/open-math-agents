# Bounded construction alternatives
No positive improvement Dec25. All these methods are distinct from
the exact local-refutation and generalized pruning results.
- Recombine equal/unequal parents by exact matching and directed
  closure; diverse punctures 160k pairs, no gain. See MATCHING-CROSSOVER.
- Arbitrary fixed-projection recoloring, one/two-label SAT; exact
  restricted refutations on 164,352,76, hyperplane degree theorem
  for additive512. Affine component variable slopes and one-bit
  piecewise affine partial UNSAT/UNKNOWN. See PROJECTION-RECOLOR.
- Published 7,3 additive512 punctured to length6: each conflict
  Cayley graph has a four-element binary subspace clique (weight2
  nonzero members). Partition into its cosets gives upper128 exactly,
  no possibility of 165 within these fixed pools.
- Published 8,4,352 punctured to length7: every one-column
  puncture has a greedy explicit conflict-clique partition into at
  most128 classes (bounds 122--128), so no possibility of 129 in
  these fixed pools. Published 9,4,1152 punctured to length8:
  randomized min-degree+1-to-2 repairs found size288; clique cover
  upper401--430 not enough to rule out353, heuristic only.
- Quinary code 5_8_5_165 from Laaksonen/Ostergard factual public data
  (source https://www.cs.helsinki.fi/u/ahslaaks/codes/).
  Exact joint symbol-pair merge SAT encodes all 10^8 mergers and
  subset selection. 7021 variables, 405809 clauses, target77,
  capped UNKNOWN after120k conflicts; local alternating merge and
  word-swap optimization far from feasibility (131+ conflicts).
  Pure alphabet restriction choose excluded symbol in every coordinate:
  exact bitset branch-and-bound max38 for 5_8_5_165 (.0077s,
  22,129 nodes), max221 for 5_8_4_1225 (.037s,97,660 nodes);
  no 77 or353 within these constructions.
- 76 low-blocker candidate pool (1572 outside words) guided
  tabu target77 best4 conflicts; binary gain SAT variable/clauses
  greatly reduced, still bounded UNKNOWN. Don't claim full search.
- Current 76 code exact restricted gain radius<=12 no gain;
  nontrivial neutral radius<=11 absent. Wider 13 radius capped,
  no global bound. Other four known baselines verified, no record.
