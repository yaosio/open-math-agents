# Uniform obstacle number for bounded tree-partition width, with NO degree bound

**Ordinary theorem, independently audited.** For every fixed w, every graph admitting a tree-partition with bags of size at most w has obstacle number bounded by

    M + 3 binom(M,2),   M = 3 w 2^w.

Equivalently, all arbitrary subgraphs of T strong-product K_w for ANY finite tree T have a uniform bound, independent of both size and maximum degree of T. This strengthens the bounded-treewidth/bounded-degree result and the bounded-component result. It uses the large-base radix interval trick below, requiring only two obstacles for each parent-child label pair regardless of how many children exist.

## 1. Integer radix codes and child intervals

Root T, number each node's children distinctly 1,...,D, where D is the maximum number of children. Take an integer q>D (q>=2 if D=0), to be chosen sufficiently large. Codes

    a(root)=1,
    a(child_j(x))=q a(x)+j

are positive distinct integers (base-q representations consisting of leading digit 1 followed by the address symbols). For any two actual tree nodes x,y,

    1 <= a(y)-q a(x) <= D

if and only if y is a child of x. Indeed D<q, so the quotient on dividing a(y) by q is exactly a(x), and the uniqueness of codes identifies the parent. Root has quotient 0, which is not a node code. No transcendental or fixed q needed.

For each vertex v in bag x, assign the label

    (depth(x) mod 3, local slot of v in [w], exact subset S_v of parent bag slots adjacent to v).

For root take the empty subset. At most M=3w2^w labels, each independent, each label has at most one vertex per bag. In a pair of labels with equal depth residue, possible adjacency requires equal node code (same bag), with arbitrary missing edges. For a pair of different residues there is exactly one potential parent-child orientation. If the child label's fixed subset includes the parent label's slot, then ALL pairs satisfying the radix child interval are edges; no other pairs are edges. Otherwise this pair of labels has no edges. Thus a parent-child label pair does not need to select arbitrary members within its permitted band: actual missing edges were encoded into the label.

## 2. Protected transverse neighborhoods need not be at the midpoint

Take distinct generic unit-circle base points for the labels. The previous tangent-cluster construction required the affine multiplier close to 1 only to keep the chosen transversal inside preselected midpoint neighborhoods. Here choose the multiplier first, and choose separate protected neighborhoods around a point of each chord where the transversal will cross.

For an ordered base pair A=(c,-s),B=(c,s) after rotation, c,s>0, let t,u be tangent parameters. The line is

    x-c = [s²(t-u)-s y(t+u)+2sc tu]/[2s+c(u-t)].

For a parent-child orientation A=parent, B=child, choose y0=s(1-q)/(1+q), which lies strictly inside (-s,s) and tends to -s as q grows. If the orientation is reversed, use q^-1 and center near the B (parent) endpoint instead. For same-bag label pairs q=1, y0=0 as before. Choose the generic circle bases so all original pair midpoints avoid all other pair chords, and no three base points collinear (automatic). For sufficiently large integer q>D, the chosen point of each parent-child chord lies sufficiently near its parent endpoint to avoid every other chord: nonincident chords have positive distance to the endpoint; incident chords only share the endpoint. Thus every designated point lies on only its own base segment and is distinct from every other designated point. Finite, tiny pairwise-disjoint disk neighborhoods about them avoid every other base-pair segment and every base vertex. Tiny base-cluster neighborhoods can also be chosen disjoint from these pair neighborhoods. Making epsilon sufficiently small preserves these strict exclusions for all perturbed segments. The fact that q can be huge is harmless: it is fixed for the finite input before epsilon tends to zero.

## 3. One wide channel suffices for arbitrary degree

Place label vertices with scalar indices a at tangent t=epsilon a. For a parent-child label pair the first-order intersection formula at its chosen y0 is

    x-c = s(q t-u)/(1+q) + O(epsilon²).

Hence all actual parent-child pairs meet this transverse line inside the interval with endpoints

    c - s epsilon D/(1+q),  c - s epsilon/(1+q)

up to O(epsilon²). All incorrect pairs have integer discrepancy a(y)-q a(x) outside [1,D], so their crossings are separated from this entire interval by at least s epsilon/(1+q)-O(epsilon²). For reversed orientation write u=q' t + e with q'=1/q and e in [-epsilon D/q,-epsilon/q]; the same separation holds with the corresponding positive constant. Choose epsilon so small that the errors are less than one quarter of this separation. Two transverse blocker segments cover all incorrect crossings outside the permitted interval, while avoiding every actual parent-child edge. They are both in the designated protected neighborhood. This uses TWO obstacles regardless of D, and no selector comb because the label includes the required child adjacency information.

For same-residue label pairs, matching node codes are equal; use the earlier three-obstacle fixed-offset (identity) lemma, including the selector for arbitrary within-bag edge deletions. For no-edge label pairs, one transverse blocker suffices. Cluster combs block same-label nonedges, exactly as before. All blockers can be thickened to simply connected disjoint polygons with strict clearances, and rational generic perturbation preserves the graph.

The total bound M+3 binom(M,2) is independent of D and n. In fact the proof gives constant obstacle number for arbitrary edge-deleted subgraphs of T strong-product K_w including unbounded branching.

## Scope

The theorem covers every graph of bounded tree-partition width (tree-partition forest can be connected with extra template edges that are absent in G; encode these in the child subset). It is stronger than bounded treewidth plus bounded maximum degree. But the class of bounded treewidth is strictly larger: wheels have unbounded tree-partition width despite treewidth 3 (Wood https://arxiv.org/abs/math/0602507). Planar graph product structure involves a bounded-treewidth factor times an arbitrary path; this theorem does not yet establish a uniform bound for either that factor alone without degree constraints or the full product. No full planar or Lean claim.
