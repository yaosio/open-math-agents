# Overnight research checkpoint (Dec25 13:32 UTC)

**The requested 51-move seven-variable witness is not found.** The
official LTS record remains50. This is not an upper bound proof;
the submission requires a positive witness.

The largest general mathematical result:
**For unary-precondition/unary-effect Boolean planning, the maximum
shortest distance to a reachable conjunction of TWO specified
literals on n≥2 variables is exactly n(n+1)/2.** This is proved
by a universal dominator argument and a matching explicit
3(n−1)-rule triangular wave family. Confirmed by exhaustive n2/n3,
independent ordinary BFS on smaller constructions, and direct
regression replay of family through n=60. See TWO-TOKEN-BOUND.md.
This is a separate general theorem, not the original fully
specified seven-variable result. Initial literature review found
the original 2026 paper handles complete goals, not this exact
partial theorem; priority/novelty requires broader review.

Other mathematical tools:
* Exact-length L and reach-minimality can be imposed simultaneously
  by repeated subpath and rule minimization (global over normalized
  endpoints, not arbitrary fixed template).
* Every selected rule has exclusive use on every successful path;
  constraints for rule supports and disjoint required clauses.
* A reachable target state whose induced target literal graph
  has one/two source SCCs costs <=13/33 at n7, including with
  guaranteed rule subsets.
* Exact uniform single-literal activation under frozen variables
  and monotone completion DP; if two seeds can uniformly complete,
  total cost <=43 at n7. See MONOTONE-COMPLETION.md.
* Regression to a two-literal requirement in <=22 guaranteed
  moves forbids every state matching it on a hypothetical
  exact-51 geodesic.
* Adaptive pair bound from guaranteed rules: D2<=n+H if H counts
  coordinate pairs not discharged by dominator-avoidance/common
  terminal tests; 553,448 independent reachable-pair controls.

Rigorous necessary minimal-representative upper bound:
224,305,589,696,458,998,009,596,296,518 normalized graph-goal orbits
out of 77,488,897,829,587,464,935,245,056,106,988,567,024,
fraction2.89468e-9 or 0.000000289468% of initial. Roughly 345
million-fold tighter than original raw normalized count, but
still ~2.24e29. This is an UPPER bound on necessary normalized
minimal candidate representatives, not an actual remaining
count or an exact global percentage of refuted original graphs.
No unreasonable exhaustive full search attempted.

Exact local reductions: all1M 3-variable semantic redundancy
and corridor tables, all exact 4-variable sorted-signature graphs,
269,280,707 representatives in8.7s (66,973,871 survive), all
restored prefilter flag+goal totals match independent counts;
weighted Shearer across all quartets/five-subsets, conditional
unconditional flags, Burnside. Four-variable corridor and
source-SCC condition combined. See MINIMAL-MOTIF-ENTROPY.md.
Exact motif library sampled 3991 signed-permutation orbits,
1.53M labeled minimal patterns, independent Floyd replay.
Exact four-state candidate count and symmetry proof independent
of any solver pilot.

Restricted exact search: complete connected incidence rank<=2;
all38 rank3 bridgeless shapes and many bridge-core families
(total966/1211 topology shapes ruled out by those theorems);
many fixed-core arbitrary seventh-variable extension families.
Structured two-chain family with positive chain fixed and
720 negative orderings,49 cross bridges, <=4 or <=5 backward
chords: 2.23B scalar choices, max34, then 15.65B AVX descriptions,
max40, exact for start0 in this restricted family. AVX-512
evaluates seven bridge cases in parallel, 3.5x family benchmark;
800k independent scalar vector lanes confirm. Numerous bounded
heuristics max50, no51. No capped run counted as exclusion.

Important correction: initial conditional distance seed-bound
solver pilot inadvertently passed conditional reachable-state
upper bounds into guaranteed waypoint shortcuts. Fixed before
further work; all affected runs only UNKNOWN; disregard prior
shortcut-deletion numbers. Mathematical source-seed bounds,
independent controls, exact counted projections, constructive
search and corrected window-only use remain valid.

Other LTS tasks monitored: code A(18,6,5)=69 exact ordinary
proof, negative checker unsupported, upstream issue357150 still
no reply 13:30; selection 29 complete local modular Lean proof,
statement PR347952 open/no accepted proof 13:15. No duplicate
notes or submissions.
