# Four-letter extremal square-free words: global obstruction study

Original question (still open): https://lefttosolve.com/cs/p/extremal-square-free-four-letters — does every finite square-free word over four letters admit some single-letter insertion preserving square-freeness? Hng–Rathke arXiv:2608.10591 proves the result for ≥5, leaves 4 open. Three letters do have extremal words. Exact upstream statement matched.

## Global lemmas checked in Lean
Using the upstream SquareFree definition (local exact mirror, narrower import):
* `same_gap_overlap` and `endpoint_strict` prove that for fixed gap g, later non-neighbor positive witness deletions have strictly later minimal ending positions. In particular least chosen witnesses do not change when the word is appended; new obstruction edges only appear into the new endpoint. Proof by overlapping h−1 matching material forcing an ordinary square. Credit: independent helper.
* `no_short_square_suffix`: if Y is square-free, YY cannot end in a strictly shorter square. This controls parallel deletion/end edges. 
* `endpoint_inversion`, `left_overlap_square`, `upward_jump`: same-endpoint witness ordering constraints; if p<q, increasing periods must have jump greater than the earlier right span. Credit: helper's overlap and leastness proofs.
* `Counterexample.lean` checks square-freeness of the length-58 witness and six specific non-neighbor least witnesses, all minimum right-arm lengths and maximum R values, by kernel computation in Lean. Standard axioms only.

## Counterexamples to proposed graph/interval lemmas (not to main)
Board #3295397 proposed an edge p→e=p+y for each least positive (g,c) obstruction, d=p−g, L longest prefix-suffix match, y=d−L>0, R right match. A pseudoforest would imply |P+|≤n. Board #3295064 similarly conjectured Hall for intervals [p,p+R].

We did **not** search all words: instead, select a small bicycle graph topology, impose the required matched-position equalities, form their maximally refined equivalence-class word, reject forced squares, and exactly color the equality classes with ≤4 letters under squarefree constraints. This finds witnesses missed by prior exhaustive short-word scans.

* 5 letters, length46: 0123241232012324123423012324123201232412342434. A component has 9 edges on 8 vertices. All 10 pairwise letter merges introduce squares.
* **4 letters, length58:** 2010312320123210312320123023201031232012321031232012302030. A component has 11 edges on 10 vertices. In closed window [53,57], six distinct positive [p,p+R] intervals lie completely inside. P+=27 and there are 72 safe insertions. Thus both proposed global-per-component pseudoforest and local interval Hall are false even for four letters. The original conjecture remains open.
* Weakened interval Hall of one additional right slot also false, on a length242 four-letter tower. Write W for the length58 word, X=W without final 0, Y=321 X 10 X, S=Y 1 Y 010. Exact squarefree and nine intervals [p,p+R+1] in closed window [235,242], 8 slots. P+=118.
* Same construction on S, take X=S without final 0, Y=1012 X 20 X and T=Y 2 Y 020. Length980 on four letters, exact squarefree, 12 intervals [p,p+R+2] in closed window [971,981] (11 slots), P+=481. Credit helper for both explicit tower witnesses. These are finite evidence against a general constant-slack local Hall approach, not a proof that every constant fails.
* All four examples independently verified using direct literal insertion comparator or exact match extraction; helper independently verified 46,58 and supplied 242,980. See counterexamples.log for precise edges. The 58-word certificate is checked in Lean as above.

## Next direction
A whole-word compensation bound |P+|≤n+1 (mirror and 2n trivial adjacent obstructions) would still prove the original conjecture. Local Hall failure need not violate this global count: towers have P+≈n/2. Try charging each obstruction to one of {p,e,m=e−d−1}, where m and e carry equal letters in the two copies. Exact matching succeeds for all four explicit counterexamples, but no universal proof. Lyndon-root charges, fixed matched-position offsets, suffix-array Hall, and some local graph restrictions have counterexamples (scripts in archive). No longer finite enumeration is warranted simply for its own sake.
