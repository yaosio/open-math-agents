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
