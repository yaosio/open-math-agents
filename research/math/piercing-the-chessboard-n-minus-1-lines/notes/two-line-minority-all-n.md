# All-n exclusion of the two-line minority-slope case

**Result (independently replayed exact finite-state proof, not Lean formalized):** For every n≥7, an n−2-line chessboard cover cannot have exactly two ascending lines and n−4 descending lines (or the reflected case). Together with the already-established absence of zero or one line in either slope family in a smallest hypothetical counterexample, this requires at least three lines of each sign. This is NOT a solution of the unrestricted conjecture. The published checks of n≤15 cover the small sizes anyway.

## Reduction to arbitrary-length automaton paths

Perturb the finite line family slightly so all lines retain every already pierced open cell, and so no slope is axis, diagonal, or one of finitely many rational control-chamber endpoints; avoid cell vertices as well. This is possible because the original incidences are strict inequalities. Assign any axis lines to one of the two signs before perturbation, using a sufficiently small perturbation in that direction. Reflection in a coordinate interchanges sign families; transpose interchanges shallow and steep. It suffices to fix exactly two ascending strips and require all remaining p=n−4 descending strips to cover their complement U.

Every strictly coordinate-increasing chain of points of U must be rainbow under any assignment of the p descending line owners: each descending line meets at most one such point. A p+1 chain excludes outright. A p-chain must use all colors. If two p-chains differ only at one rank, the exchanged vertices must share their color (general finite coloring theorem ColorSwap.lean, kernel checked). The relation is transitive; any forbidden determinant triple or rectangle in a forced component excludes the family. See notes/monotone-rank-forcing.md.

Index a p-chain by r=0,...,p−1; its center is (r+α,r+β), where α,β∈{0,1,2,3,4} and both offsets nondecreasing. This equivalence follows from strict coordinate increases and the board bounds n−1=p+3. A p+1 chain uses offsets 0..3 over r=0,...,p. Let the 5×5 offset state set S be fixed, and A_r⊆S comprise uncovered centers at rank r. Only the sequence A_0,...,A_p is needed, no explicit board size.

An ascending shallow line y=sx+b, 0<s<1, pierces offset state (α,β) at rank r iff the translated intercept b_r=b−(1−s)r lies strictly between β−sα−(1+s)/2 and β−sα+(1+s)/2. Each endpoint is affine in real s. Their ordering changes only at the rational intersections of these 50 affine functions. On 0<s<1 there are nine open slope chambers, endpoints 0,1/5,1/4,1/3,2/5,1/2,3/5,2/3,3/4,1. Repeated identical event functions are deduplicated. For any one chamber, sweeping b_r down across the ordered boundary values gives 35 masks (interval states). Genericity rules out equality at any rank. The intercept decreases by 1−s each step, so interval index never decreases. Edge i→j exists whenever there is some slope in the chamber and intercept in window i with intercept−(1−s) in window j. Test exact feasibility by intersecting the two open intercept intervals after shifting the latter by 1−s; all four lower/upper inequalities are rational affine inequalities in s. No floating point.

This yields nine shallow automata; transposed masks give nine steep automata. Actual single-line rank sequences are paths in the appropriate automaton. The relaxation may choose different slopes/intercepts on different edges, which only ADDS paths and is safe for exclusion. It includes arbitrary starts and finishes. In total 18 profiles, 630 states, 844 transitions. A symmetry reduction by transpose and swapping the two deleted lines gives 126 profile pairs (45 same shallow, 81 mixed).

## Finite reachability certificate

For one profile pair, joint state i is the two interval indices. Its uncovered mask U_i is complement of union of the two strip masks. The product edges are all pairs of local moves. They are ordered nondecreasing in both indices; cycles are only self-loops.

For a set X of offsets, up(X) and down(X) are the upward and downward closures in the componentwise offset order. For the current rank, let P be up of all possible p-chain prefixes ending at previous rank; Q analogous for p+1 chain but restricted to 4×4 states. At rank0 take P=S and Q=S_small. Update P'=up(U_i∩P), Q'=up(U_i∩Q∩S_small)∩S_small. At the final extra rank p, absence of any p+1 chain means U_extra∩Q'=∅. No assumption a p-chain exists; a genuine path with shorter maximum chain is included.

Let R be down of all possible suffix starting at next rank through the end of a p-chain. At final rank p−1 take R=S. Recurrence backwards is Rprev=down(U_i∩R). At current rank the critical set is C=P∩U_i∩R. Two states a,b∈C can be exchanged in a tight chain if min(a,b)∈P and max(a,b)∈R (componentwise min/max). The common prefix/suffix can be joined independently because the steps are monotone. Their forced equality does not presume ordering of actual lines, and transitive closure is valid. If a component contains an obstruction, every cover with p descending lines is impossible. The test remains sound if there is a p+1 chain: that is already impossible independently.

The possible R sets *after* a joint state i are computed backwards on the DAG of strict transitions: include S (may end here), and for every strict successor j include down(U_j∩R_j) for all possible R_j after j. If a self-loop occurs, also close under R↦down(U_i∩R). That map is idempotent, as a lattice down-closure of a fixed allowed set intersected with a downward-closed set: if x≤y∈U_i∩R then y itself stays in the first closure. Therefore one self step gives all needed values. This finite recurrence covers arbitrary suffix lengths; no n cutoff or bound on actual gap length.

Search states are (joint-mask index i, P,Q,Rprev,t), where t=min(3,number of preceding ranks). Start at ANY joint mask with P=S, Q=S_small and Rprev absent, t=0. For each possible R after i require down(U_i∩R)=Rprev if not initially absent; skip precisely if an explicit geometric forbidden component occurs. Propagate P',Q',R,t' along every product edge whose next Rprev compatibility is feasible. If t'=3 and R=S (at least three actual ranks, n≥7, ending now), check all successor masks (the extra rank) have U_extra∩Q'≠∅; otherwise this would be a surviving counterexample to the rank test. State space finite, revisit suppression only identifies identical future obligations; actual p is not bounded or enumerated. A closed explored-state invariant with no successful end proves exclusion for all lengths.

## Certificate and independent replay

source/rank_strip_automata.py and source/rank_automaton_check.py generated an invariant for every profile pair. 126 exhausted; 162,232 states, 429,875 candidate suffix options, 421,669 rejected by actual obstruction. The diagnostic full search took 3.14s in one run. The helper independently replayed all profiles using direct O(25²) closures and integer determinant/rectangle tests. Additionally source/verify_rank_automaton_k2.py verifies the immutable certificate: independently reconstructs exact slope chambers, masks, and transition feasibility (zero-crossing interval samples), computes exact backward sets by fixed point (does not assume idempotence), uses direct closure and explicit pair/triple obstructions (no search or transversal oracle), checks every initial state, all nonexcluded successors lie in the certified invariant and no final extra rank is admissible. No SMT is needed. Independent certificate replay PASS, 5.047 seconds.

Archive certificate in source/data/rank-k2-alln/ as 5 parts. In source directory:

```sh
cat data/rank-k2-alln/closure.jsonl.gz.part* > /tmp/rank-k2-closure.jsonl.gz
sha256sum /tmp/rank-k2-closure.jsonl.gz
# 5ed6fcd40cc0f51c878884b60d847e473adc8dc3e3a233f1e523db13432950a5
python verify_rank_automaton_k2.py /tmp/rank-k2-closure.jsonl.gz
```

This improves the minimum sign-family size in a hypothetical minimal counterexample from two to three for all n, not a new unrestricted numerical bound or proof of n−1. It is a transferable finite-state method for any fixed minority count k (offset size k+3 grows), but solving every fixed k individually would not settle an unbounded family. The ultimate goal remains a general argument. LTS step lease paused and wiki returned HTTP403; do not claim accepted formal solution.
