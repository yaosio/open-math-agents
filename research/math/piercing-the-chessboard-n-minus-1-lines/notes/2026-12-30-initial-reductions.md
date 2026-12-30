# Exact affine restrictions for Keller's chessboard conjecture

Target: https://lefttosolve.com/p/piercing-the-chessboard-n-minus-1-lines
Status: partial ordinary proofs and exact computational checks; no solution or Lean verification claimed. The known upper bound is n−1; the aim is to exclude n−2 lines globally.

## Literature baseline

- Ambrus, Bárány, Frankl, Varga, https://arxiv.org/abs/2111.09702 : n−1 upper construction, asymptotic lower bounds and small-board exact computations.
- Alkauskas, https://arxiv.org/html/2611.12329v1 : particular complementary slope classes admit the desired lower bound, but the three-type relaxed monotone-path problem already admits a 17-path cover at n=19. Actual affine constraints matter.
- Matić–Radoičić, https://arxiv.org/abs/2611.19816 : asymptotic lower bound near .75205n.
- Varga, https://hexagonmath.org/pdf/2612.08161v1 : limitations of fractional weighting arguments.
- Existing LTS board: one-sided path relaxation fails; previous heuristic and symmetric searches are not global exclusions.

## Minimal counterexample restrictions

Use [0,n]^2 partitioned into open unit cells. A finite family piercing every cell can be generically perturbed, since each incidence is an open condition; hence slopes and intercepts can avoid any finite collection of forbidden equalities (grid vertices, vertical lines, equal slopes, etc., when not restricting slope classes).

Let n be the smallest counterexample, and pad with distinct lines if necessary to obtain exactly n−2 lines. Every integer-aligned k×k subboard, 3≤k<n, needs at least k−1 lines meeting its open cells.

1. Each line meets all four (n−1)×(n−1) corner subboards. For a line ax+by=c in board-centered coordinates, scale |a|+|b|=1. Meeting all four open squares implies |c−aδ_x−bδ_y|<(n−1)/2 at δ_x,δ_y=±1/2. The maximum is |c|+1/2. Consequently |c|<(n−2)/2: every line meets the central open (n−2)×(n−2) square. For corner subboards of side n−r, each misses at most r−1 lines; any line missing the central square of side n−2r misses at least one corner subboard. In particular at most 4(r−1) lines miss that central square.
2. Fix k=n−r≥3. If S is any r of the lines, deleting S leaves k−2 lines, insufficient for a k×k subboard. Thus some cell there has nonempty full owner set contained in S. For r=1 each line has a private cell in every (n−1)×(n−1) subboard. For r=2 every pair of lines without a private cell in a given subboard has its own exclusively double-owned cell. More generally let Q be q lines with no private cell, q≥r. If N_t counts cells whose t owners all belong to Q, then
   sum_{t=2}^r N_t choose(q−t,r−t) ≥ choose(q,r).
   This follows by counting r-subsets containing an owner set. Hence at least ceil(q(q−1)/(r(r−1))) such cells are required.
3. (Helper) In the x-slab of the subboard, the Q lines cannot contain 2r−1 lines whose vertical order stays fixed. Choose the odd-ranked r lines S. Any cell pierced by two of them is pierced by an intervening unchosen line: at the two interior points on the outer graphs, the middle affine graph crosses the vertical-coordinate range (use the containing open convex cell and continuity). More explicitly, signed distance to the middle graph has opposite signs at the two points. There is no private cell among Q, and hence no owner set contained in S, contradiction. With generic distinct endpoint heights, the rank permutation from left to right has no increasing subsequence of length 2r−1. Partition into at most 2r−2 decreasing subsequences; every pair in a decreasing subsequence has an actual crossing in the slab. This lower-bounds crossing counts by the sum of binomial(q_j,2), minimized for balanced class sizes. In particular a parallel family can contain at most 2r−2 members of Q.

## Exact digital straightness lemma

By D4 symmetry, each nonvertical shallow line can be represented as y=sx+b with |s|<1 (the steep case transposes axes). For integer x=i on the board, encode floor y(i) by k_i∈{−1,0,...,n}, clipping values below 0 to −1 and above n to n. Let (l_i,u_i) be (−∞,0) if k_i=−1, (n,+∞) if k_i=n, and (k_i,k_i+1) otherwise.

Realizability by a generic affine line is **equivalent** to the strict rational slope interval being nonempty:
  L=max(−1, (l_j−u_i)/(j−i): i<j, finite endpoints)
  U=min( 1, (u_j−l_i)/(j−i): i<j, finite endpoints).
Signs or other slope restrictions can tighten the initial interval. For fixed s, an intercept exists exactly when max_i(l_i−si)<min_j(u_j−sj); this is exactly the family of pairwise inequalities defining L,U, together with the same-index inequalities which hold automatically. Infinite endpoints need no constraints. Thus if L≥U, at most FOUR boundary sample indices certify infeasibility, using a lower witness pair and upper witness pair (or slope boundaries). This admits small lazy clauses rejecting nonstraight digital paths without enumerating all line traces.

For |s|<1 and a generic line, the cells pierced in column i are exactly the in-board rows among k_i,k_{i+1}. These differ by at most one. Transpose for steep lines. Positive shallow increments on an uncensored line therefore form a binary word.

## Count of positive shallow increment patterns

For n steps normalize floor y(0)=0, 0<b<1, 0<s<1. There are exactly
  f(n)=1+sum_{q=1}^n (n+1−q) φ(q)
distinct increment words (the classical finite mechanical-word count, not a novelty claim). Proof: partition the open parameter unit square by b=k−is for i=1,...,n and k=1,...,i. On each chamber the floor sequence is constant; conversely its parameter region is convex. The i added segments are parallel, and each earlier intersection at reduced s=p/q contributes one interior intersection with the new group precisely for 2≤q<i and q not dividing i. Thus the increase is i+sum_{2≤q<i, q∤i} φ(q)=sum_{q=1}^i φ(q), using the divisor sum identity. Summing proves the formula. In particular n=19 yields only 816 possibilities instead of 2^19=524288, over 642 times fewer. This is a restriction on individual positive shallow uncensored increment words, not a 642-fold global cover bound.

Exact enumeration in source/affine_traces.py uses slopes between all rational grid-corner crossing events (denominators ≤n), and sweeps every intercept event, with integer bitsets for open-cell incidences. Enumerating a generic representative suffices because all strict cell incidences are preserved within each parameter chamber. D4 transforms give all traces. source/verify_increment_patterns.py independently enumerates realizable prefixes using the interval test and compares with the totient formula. Exact counts: n=16 has 24,816 distinct open-cell traces (24,580 intersect central square), 498 increment words; n=19 has 47,974 traces (47,690 central), 816 increment words. No finite covers have yet been excluded by this new implementation.

## Next steps

Exploit hereditary private cells, crossing counts, boundary sign groups, and affine consistency together. Seek an unrestricted theorem; restricted families or finite checks are not an answer for all n. Investigate the outer-layer surplus and its forced private interior cells, and exact geometric feasibility in a compact SAT model (not arbitrary monotone paths).
