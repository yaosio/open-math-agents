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

## Restricted boundary theorems (helper)

For n≥4, any line meeting the central L1 diamond of radius 1 pierces at most four perimeter cells: rotate/reflect to y=n/2+s(x−n/2)+b, 0≤s≤1, |b|≤1. On x∈[2,n−2], y∈[1,n−1], and y(0)≤n−1, y(n)≥1. Left end can pierce at most two perimeter cells: normally at most two in column 0; if bottom cell in column 1 is pierced then y(1)<1, hence only bottom cell in column 0 can be pierced. Right end is symmetric. At n=3 one line hits at most five cells, below nine. Thus any cover restricted to these lines needs n−1. Boundary incidences containing a corner do not increase the bound.

For slopes exactly ±1 the optimum is n: any line hits at most four boundary cells. Equality n−1 would require every line to hit four distinct boundary cells with no overlap. For positive slope with noninteger intercept k<b<k+1, k≥0, a four-cell trace has adjacent pairs in the left column (rows k,k+1) and top row (columns n−2−k,n−1−k). In the cyclic perimeter order beginning at bottom-left, the starts of the two dominoes have opposite parity. The cases b<0 and negative slope follow by board symmetries. But a disjoint domino tiling of an even cycle requires all starts to have the same parity. Hence n−1 impossible. Parallel positive diagonals suffice with n lines (each covers two successive diagonal cell levels). Intercepts can be perturbed while retaining exact slopes and open-cell coverage.

For slopes with direction ratio at least 1/2, a line pierces at most five perimeter squares. Opposite-side full-board chords pierce at most four, and adjacent-side chords at most five (rotate shallow; entry side intersects at most two cells, exit horizontal strip of width at most 2 intersects at most three). Thus such a counterexample needs at least four adjacent-side chords each attaining five perimeter cells. These are restricted slope results; none establishes the unrestricted claim.

## Further boundary insight: extremal private-cell slope witnesses

(Helper) Choose a hypothetical n−2 cover minimizing the number of lines outside Alkauskas's allowed slope classes 0<s≤1 or s≤−1 (vertical/horizontal may be generically perturbed while preserving open-cell incidences). Any wrong ascending steep line has a private set of cells whose diagonal levels j−i span at least 2: otherwise a slope +1 line can pierce every private cell (intercept intervals (j−i−1,j−i+1) have a common intersection), and replacing it preserves the cover while reducing wrong-family count. Analogously a wrong descending shallow line's private cells have j+i spanning at least 2, since a slope −1 line could otherwise replace it. More generally an extremal cover minimizing the number of non-diagonal lines requires each remaining non-diagonal line to have both forbidden-diagonal-direction witnesses. These are exact necessary conditions for the chosen extremal cover, not for every possible cover.

For any set of cells and candidate positive slope s, the intercept intervals are (j−s(i+1),j+1−si). Pairwise intersection is sufficient for a universal intercept: finite open intervals on the real line obey the Helly property. Thus exact feasibility of replacing a line by a line from a prescribed slope interval has a pairwise rational test, with at most four cells witnessing impossibility. The negative-slope formula exchanges the left/right endpoints. This extends the four-position straightness criterion to ownership sets.

Important negative result (helper): outer perimeter cover, central-square intersection and central private cells alone cannot settle the conjecture. For n≥6 take y=(x+1)/(n−1/2) and its three quarter turns. The line crosses y=1 at x=n−3/2, covering all bottom cells except the last, which is covered by its rotation. The four lines cover the perimeter and each has an exclusive central cell (for the original line (n−2,1)). They meet the central square. In particular at n=6 there are exactly n−2 such lines, but the interior is not covered. A successful argument must couple genuine interior coverage or many subboards with the boundary.

## Lazy exact-geometry SAT implementation

source/lazy_affine_cover.cpp encodes each of n−2 lines by n+1 one-hot clipped boundary floor states, monotone sign, adjacent changes at most 1, and the at-most-four-position consistency theorem. A finite failed consistency check learns a clause ruling out the witness combination, not merely a full model. Each central-intersecting line is horizontal or vertical type, using the appropriate coordinate order. Reflection/transposition makes it enough to consider 0≤h≤floor((n−2)/2). This model is for hypothetical smallest counterexamples only, because the central condition uses the smaller-board theorem. Small known cases are smoke tests, not new mathematical records; SAT UNSAT outputs without independently checked proof certificates are exploratory.

## Stronger hereditary replacement condition

For subboard side k=n−r≥3 and t≥r selected lines S, the cells whose full owner sets belong to S must require at least t−r+1 arbitrary lines to pierce. Otherwise remove S, replace by at most t−r lines, and cover the subboard with at most (n−2−t)+(t−r)=k−2 lines, contradicting smaller-board minimality. In particular any pair of lines in an (n−1)^2 subboard has an exclusive-to-pair cell set that **cannot** be pierced by a single straight line. This is strictly stronger than the singleton private-cell restriction: replacement forbids even merging two lines into a brand-new line.

For a finite set P of cell centers, let K=conv(P). An affine line of normal v≠0 pierces every corresponding open unit cell iff a common intercept lies in the intervals (v·p−||v||_1/2,v·p+||v||_1/2). Equivalently width_v(P)<||v||_1. Hence there is no single-line transversal exactly when
    K−K ⊇ [−1,1]^2.
Indeed the directional support functions of K−K and [−1,1]^2 are width_v(P) and ||v||_1, respectively, and compact convex-set containment is equivalent to support-function domination in all directions. Central symmetry means it suffices to test (1,1) and (1,−1) in K−K, or K intersecting each of its two unit diagonal translates. This is an exact geometric nonmergeability test, available for every pair S and corner subboard. Alternatively, normalize ||v||_1=1, v_x≥0, and consider v_y≥0 and v_y≤0 separately. Within each of these two sectors the admissible v_x values form the intersection of interval constraints from all center pairs, so emptiness has at most two pair witnesses (four centers), up to eight centers across both sectors. This gives small certificates for local nonmergeability.
