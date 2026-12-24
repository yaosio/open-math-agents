# Delayed-marker gate route (21:14 UTC)

The earlier verified transfer shows that a hypothetical depth-28 16-key tree implies a 15-key median tree with overall depth ≤27 and depth ≤26 whenever designated key m is below the answer. This is only a necessary condition; it may be feasible.

New Lean theorem Cut.marked_min_gate (MarkerGate.lean) applies after an arbitrary prefix of comparisons not involving m. If the next query involves m and a retained key x, choose the m<x outcome and fix m as global minimum. Deleting m gives a 14-key lower median tree on the preexisting unmarked partial order. In addition to accounting for the query already spent, the original low-marker penalty is now unavoidable; a further comparison involving m is mandatory whenever x lies above the smaller selected answer. With no prior prefix, the necessary 14-key strategy has 25 worst-case comparisons and ≤24 when x is above the lower median (equivalently, dual rank8 with designated key low). The dual maximum-deletion branch supplies a different, weaker constraint.

This does NOT yet refute the 15-key problem: m might be compared only after a prefix. A potential smaller proof would maintain an adversarial unmarked 14-key state, showing that every possible first marker comparison is forbidden by one of these smaller biased budgets, and every unmarked comparison has a continuing hard outcome. A leaf without touching m cannot select the original median. The ordinary rank7(14) lower bound 25 is tight at the root, so this must establish a biased lower bound rather than merely quote 25.

Experiments:
- New interval-based weighted solver independently audited on 1,668 raw small tests.
- n14 rank8 with marked-low penalty1 and b25 remains UNKNOWN at 1.5M states using full prior ordinary indexes.
- The published unmarked optimal 14-key lower median tree (SEA 14_6.rs) has a feasible maximal-length 25-comparison path with each choice of marked key above the answer (2,791 maximal-depth leaves visited to cover all keys). Thus the publicly known optimum does not immediately furnish a biased strategy. This is not a refutation of all optimal trees.
- Larger 5M-state/330-second biased 14 pilot started 21:14 UTC, command session80383. Watchdog must not duplicate or intentionally interrupt. 
