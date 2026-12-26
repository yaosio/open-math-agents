# Exact local de Bruijn cycle rearrangement

For arbitrary alphabet size and order, a de Bruijn cycle is a successor permutation of length-n words forming a single cycle, with each successor shifting and appending. All states with the same (n-1)-tail have interchangeable successors. Cut the cycle after all states belonging to selected tails. Every compatible Euler ordering of the resulting segments preserves the de Bruijn property and exhausts changes supported on those tails. Every original violating interval must contain an internal cut, or it survives intact. Its internal tail set is a mandatory hitting constraint; supersets of other constraints are redundant.

## Count and enumerate survivors
Group tails by identical bit signatures of constraints they hit. Selecting r of m identical-signature tails contributes binomial(m,r) possibilities and identical coverage. DP over selected count and union of coverage signatures counts subsets exactly. To enumerate, branch on the first selected tail of the smallest uncovered mask and exclude earlier branches' choices; choices are disjoint. Pairwise disjoint masks bound the additional required number. Check enumerated totals against the independent DP.

## Exact segment search
For each letter pair, write increments +1,-1,0. Segment profile is (total,min-prefix,max-prefix), including empty prefix. Joining gives sum of totals, min(A.lo,A.total+B.lo), max(A.hi,A.total+B.hi). Width is monotone under either extension. A narrower prefix with equal accumulated total dominates a wider one under a common suffix. Fixed used-segment subsets have the same total. SegmentProfile.lean verifies these reusable rules.

Build directed compatibility edges only for pairs whose tails match and whose concatenation discrepancy is <=n. A valid cyclic ordering induces a perfect matching. Remove edges not in any matching via alternating SCCs; reject a smaller forced subtour. During DFS use unresolved degree/matching necessities and the monotone prefix range bound. None of these are heuristic cuts.

## Exact local measurements
* n3 k7: candidate discrepancy4 with five violating pairs. 29,841 of 211,876 four-tail choices satisfy hitting constraints. Same 29,841 cases: baseline 41,344,351 nodes/15.410s; matching support 965,831 nodes/1.579s (42.8x fewer nodes, 9.76x wall improvement), no caps, no witness. Thus no <=4-tail change of THIS candidate repairs it. Five-tail search 529,524 eligible sets, 547,302,051 nodes, 30 capped, no witness; not complete.
* n4 k5: candidate discrepancy5 with four bad pairs. Zero <=4-tail hitting sets. Of 234,531,275 five-tail sets exactly 265 qualify (6951 branching nodes); all fail root Hall, 0.0205s, zero DFS nodes. Of 4,690,625,500 six-tail sets exactly 95,404 qualify (288208 branching nodes); all fail root Hall, 2.996s, zero DFS nodes. Therefore any optimum4 cycle differs at >=7 tail rules from this particular candidate. The larger sampled 8/10-tail cases were also negative but not exhaustive.

These are exact restricted local bounds, NOT proofs that optimum words do not exist. Code and logs in this directory reproduce the experiments.
