# Saturated-anchor reduction for uniform set packings

This is the general combinatorial principle behind the 18-coordinate search. It is not tied to a particular code or a guessed automorphism group.

**Lemma (degree-defect anchor bound).** Let a family of M distinct w-subsets of a v-set have point degrees at most r and pair degrees at most lambda. Put
```
h = max(0, w M - v(r-1))
delta = (v-1) lambda - (w-1) r.
```
Then at least h points have degree r. If x has degree r, at least max(0,h-1-delta) other degree-r points y have pair degree d(x,y)=lambda. In particular, when h>=1 and h-1>delta, there exists a saturated full-degree pair.

Proof: if H points have degree r, the total degree wM is at most H r + (v-H)(r-1), so H>=h. For a full point x the sum of incident pair degrees is (w-1)r. The sum of nonnegative integer pair defects lambda-d(x,y) is delta. At most delta other points can have a nonzero defect; at least H-1-delta full-degree neighbors are thus saturated. This proves the result. If delta is negative, a full point cannot exist.

For triple packings (no repeated triple), lambda <= floor((v-2)/(w-2)): common blocks through a pair have disjoint residual (w-2)-sets. A full point link is a packing of pairs by (w-1)-subsets of v-1 points; any sharper known link bound r is especially valuable. Normalizing a saturated pair partitions all but (v-2) mod (w-2) residual points into lambda disjoint groups of size w-2, reducing relative embeddings to permutations of groups, their internal positions, and the leftover points. This is a symmetry *reduction* of arbitrary packings, not an assumption that a solution has symmetry.

**Application:** v=18, w=5, M=70, r=20, lambda=5 => h=8, delta=5. Every full point has at least two other full neighbors sharing all five possible pair blocks. Hence two full links can be glued around a common saturated pair; a third full link is guaranteed on at least one eligible point, letting us branch only on its saturated local choices.

**General second step:** Given any fixed partial packing F, let c_i be a safe upper bound on additional words containing point i, obtained by solving a local compatible clique problem or using any combinatorial upper bound. If sum c_i < w(M-|F|), no completion exists. Otherwise slack = sum c_i - w(M-|F|), and in any completion point i must receive at least max(0,c_i-slack) and at most c_i additional incidences. Enumerating every locally compatible subset in that narrow range at a chosen point is a complete conditional branching rule. If a local enumeration is truncated, it cannot certify nonexistence. These rules apply to arbitrary uniform packing problems, with compatibility adjusted to the relevant distance bound.

The anchored classification, relative gluing, and local exact branch bounds in this folder are ordinary reproducible mathematical/computational results. They are not yet a claim of a complete LTS submission.

## Mandatory full-point alternative covers

If at least h total points must be full, f of them are already fixed and H is the set of remaining points whose local capacity permits full degree, every subset S of H of size |H|-(h-f)+1 includes at least one full point. Indeed, the complement has only h-f-1 positions, so cannot contain all required full points. If |H|<h-f, the case is impossible. Each anchored point with the degree-defect guarantee also supplies a mandatory set containing some full neighbor; different anchors can furnish different such sets.

This gives a family of alternative disjunctions: any one mandatory set suffices. To prove impossibility, we select the disjunction with smallest estimated total cost, enumerate all saturated local cliques for its points, and rule out all remaining completions. We need not check every full candidate point, much less every possible subset of full points.

For the 70-word task, H comprises the 16 nonanchor points whose exact local upper bound permits degree 20; at least 6 must be full. A valid alternative cover contains |H|-5 points. The saturated neighbors of either x or y are also valid covers. glue_third_cover.cpp counts the local saturated clique lists first and chooses the cheapest cover; a capped list remains unknown, never a negative. On the same 500-case batch from offset 1000, the original third-anchor rule took 27.625 seconds and the new cover rule took 10.499 seconds (~62% less wall time), both refuting all 500 with zero node timeouts. Hardware/other load may vary, so this is a pilot, not a guarantee. A full alternate sweep of all 20,865 branch-unknown cases is underway in parallel with the original third-stage pipeline.

A further optional refinement: on the set of potentially full points, put an edge where the fixed and remaining blocks can still saturate the pair degree (a safe upper bound uses the size of the union of available residual triples divided by 3). Every actual full point belongs to a full-point subgraph of minimum degree at least two in this setting. The 2-core of the possible edge graph must therefore contain every full point, including the two anchors. Deleting a subset of candidate full points that leaves fewer than eight vertices in the 2-core (or deletes either anchor from it) gives another mandatory disjunction. The pilot glue_third_core.cpp refuted the same 500 cases with 5,999,337 nodes but 11.939s wall vs the simpler cover 6,173,682 nodes/10.499s. Not used in the primary replay: small search reduction did not pay its overhead. A negative optimization result worth preserving.
