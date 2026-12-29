# Bounded obstacle number for bounded treewidth and bounded maximum degree

**Ordinary theorem, independently audited.**
For every pair of constants k,D, there is a constant M(k,D) such that every graph of treewidth at most k and maximum degree at most D has obstacle number at most M(k,D). More directly, every subgraph (including arbitrary edge deletions) of T strong-product K_w, for any tree T of maximum degree at most d and fixed w,d, has obstacle number at most

    m + 3 binom(m,2),   m = 3(d+1)w.

This handles families of exponential local growth, which cannot have a fixed number of additive index differences, and goes beyond bounded bandwidth. The proof extends BOUNDED-BANDWIDTH-CONSTRUCTION.md by replacing fixed differences with prescribed positive affine index transformations.

## Affine channel lemma

Fix m independent labels and choose generic circle base points as in the bounded-component construction. Each label has a finite set of distinct real indices a. Place its vertices at tangent parameters t=epsilon a. For each ordered pair of labels, all edges satisfy one prescribed affine relation b=q a+e0, q>0, and translations e0 arbitrary. Assume q is sufficiently close to 1 (depending only on the generic bases) that y0 below lies in the pair's protected midpoint neighborhood. There can be arbitrary missing edges satisfying the relation, and pairs with no edges. Finite index sets need not be integral or bounded uniformly.

As before, rotate a label pair to (c,-s),(c,s) with c,s>0. Depending on label ordering, one replaces q by its reciprocal and e0 by -e0/q. Write e=epsilon e0. At transversal height y, the line from A(t) to B(u) has equation

    x-c = [s^2(t-u)-s y(t+u)+2sc t u]/[2s+c(u-t)].

At y0=s(1-q)/(1+q), its first-order term is s(q t-u)/(1+q). For desired relation u=q t+e, all intersections are therefore within O(epsilon²) of x0=c-se/(1+q), uniformly over the finite set of vertices. For every incorrect pair, x-x0 is an order-epsilon term proportional to q a-b+e0, plus O(epsilon²). Since the set of nonzero discrepancies is finite and has positive minimum magnitude, taking epsilon sufficiently small gives a central channel separated from every forbidden pair. The same first-order distinction holds uniformly for y in any fixed O(epsilon)-width strip about y0. The protected neighborhood is available since q may be chosen arbitrarily close to 1 and epsilon arbitrarily small.

For the matching family u=q t+e, write x=c+F(t,e)-M(t,e)y, with

    M(t,e)=s((1+q)t+e)/(2s+c((q-1)t+e)).
    F(t,e)=[s²((1-q)t-e)+2sc t(qt+e)]/[2s+c((q-1)t+e)].

M_t(0,0)=(1+q)/2>0, and F(t,0)-y0 M(t,0)=2scq t²/(2s+c(q-1)t). Define Y=F_t/M_t. Then Y(0,0)=y0 and Y_t(0,0)=4cq/(1+q)>0. By continuity M_t>0 and Y_t>0 throughout a fixed neighborhood of (0,0). For a specific t_i and y_i=Y(t_i,e), the derivative of x(t,y_i) with respect to t is M_t(t,e)(Y(t,e)-Y(t_i,e)), strictly negative below t_i and positive above. Thus line i is uniquely leftmost among all matching lines at y_i, and distinct t_i give distinct y_i. These contact points lie inside the actual segments as epsilon tends to 0.

For the finite input choose K>0 such that all contact heights lie in [y0-K epsilon/2,y0+K epsilon/2]; this follows from Y,y0 being smooth and t_i,e=O(epsilon). The transverse blockers at y=y0-K epsilon cover all off-relation intersections on both sides of the central channel and miss all relation intersections. A selector comb with vertical spine left of every matching line over the contact-height strip, and horizontal teeth reaching the exposed contact points of exactly the unwanted matching pairs, lies strictly above the transverse blockers. The spine can be chosen inside the central channel because the matching lines differ from x0 by O(epsilon²) there. It can avoid all other-offset lines as well, though this is not required for correctness. Thin polygonal regular neighborhoods make every contact robust, with positive distance from all retained edges and vertices. One outer comb per label kills all same-label pairs, and each pair's blockers lie in its protected midpoint neighborhood. General-position perturbation finishes as before. If no relation pairs exist, one transverse blocker suffices. Thus obs<=m+3 binom(m,2).

## Encoding rooted bounded-degree trees by affine maps

Fix w,d, and m=3(d+1)w generic bases. Choose a transcendental q>1 sufficiently close to 1 for both q and 1/q to satisfy the channel condition in every pair. Root T. Number each node's children distinctly from 1,...,d (root's child index is 0). Assign each node x a real code

    a(root)=1,
    a(child_j(x))=q a(x)+j.

Distinct node addresses give distinct polynomials in q, hence distinct real codes. In particular an equality a(y)=q a(x)+j occurs only for the j-th child, if one exists; root cannot equal such a value because all codes are positive and q>1. For each vertex of T strong-product K_w, label by (depth mod 3, child index of its tree node, local slot in [w]), and use its tree-node code as scalar index. Same-label vertices never adjacent. For two labels of the same depth residue, the only possible edges are within a common bag, so indices must be equal. For two different depth residues modulo 3, there is exactly one possible parent-to-child orientation; the child label prescribes j, hence the affine relation a(child)=q a(parent)+j. The child index 0 rules out that parent-child possibility. Arbitrary edges may be deleted from the template using selector combs. This proves the uniform bound.

## Corollary for arbitrary bounded-degree bounded-treewidth graphs

By the tree-partition theorem of Ding–Oporowski, refined by Wood (https://arxiv.org/abs/math/0602507), for k,D>=1 there is a tree-partition with width w <= 24(k+1)D. Its quotient forest has degree at most wD, since every bag-to-bag adjacency requires an actual edge incident with a vertex in that bag. For a disconnected graph, join the quotient components by a path of edges between chosen roots; maximum degree increases by at most two and these edges are only template edges, not necessarily original graph edges. Thus G is a subgraph of T strong-product K_w for a tree T of maximum degree d<=wD+2. Apply the previous proof, allowing arbitrary template edge deletions. Edgeless graphs have obstacle number at most one. The displayed bound therefore depends only on k,D and not on n.

This is an infinite-class result, not a bound for all planar graphs (their treewidth/degree can be unbounded). The positive affine channel argument avoids the exponential-growth limitation of fixed additive displacements. The planar product-structure theorem suggests the next possible step: a treewidth-three factor times an arbitrarily long path, but the affine and additive shifts do not commute in one scalar coordinate, and the tree factor may have unbounded degree. No claim for that product is made here.

Prior-work search located tree-partition theorems and obstacle-number FPT in vertex cover (https://arxiv.org/abs/2206.15414), but no direct equivalent obstacle bound from this method. No priority claim is made.

## A precise limitation of periodic one-coordinate product encoding

Independent audit found a structural obstruction to merely adding periodic path-residue labels and extra affine maps for T strong-product P. Suppose the labels are finite tree-node types times path residue modulo L, and for each declared pair the tree-edge and path-successor maps are positive affine. For path length at least 2L+1, the L-step path monodromy A_type at residue 0 is nonidentity because scalar indices at two vertices of the same label must differ. Along any tree edge F, comparing commuting squares at path coordinates 0 and L gives F A_parent = A_child F at two distinct inputs, hence identically. If all A are translations, their nonzero shifts d_type satisfy q_F d_parent=d_child; dividing indices by d_type makes every tree map a translation. If they have multipliers r!=1, conjugacy preserves r and maps the unique fixed points c_type; subtracting those makes every tree map a scaling. In either case the finite collection of tree maps in normalized coordinates commutes. At a fixed path coordinate, depth-h tree codes then depend only on counts of finitely many transformations, so at most polynomially many distinct codes per label can occur. Complete binary trees have 2^h vertices at depth h, a contradiction. Thus this natural periodic finite-state scalar scheme cannot treat unbounded binary tree × path. Nonperiodic labels, another coordinate, or a different geometric construction are not excluded.

## Vertex-integrity extension, including unbounded-degree stars of bags

Suppose deleting a set S of k vertices leaves only connected components of size <=w. Give each vertex of S its own label. Each other vertex is labeled by its local component slot in [w] and the exact subset of S to which it is adjacent. This uses m<=k+w·2^k labels, each independent. Between two nonspecial labels, allowed edges only join identical component indices; apply the bounded-component matching-channel lemma. Between S and a nonspecial label, the pair is either complete or empty by definition: no obstacle or a single transverse blocker in the appropriate protected neighborhood. Between two S labels the same logic holds trivially. Cluster combs and final perturbation work as before. Hence

    obs(G) <= m + 3 binom(m,2),  m=k+w·2^k.

This handles arbitrary degrees (e.g. arbitrary subgraphs of a star of bags of bounded size), but not an unbounded hierarchy of such stars. Bounded vertex cover is a previously known case; no novelty claim is made.

## Rational coordinates suffice

Transcendence is convenient but unnecessary. Choose q=(p+1)/p with an integer p>d, sufficiently close to 1. For distinct addresses the difference polynomial has integer coefficients of magnitude at most d (or leading coefficient 1 if the depths differ). The rational-root theorem forbids this rational q as a root, since its reduced denominator p would have to divide a nonzero leading coefficient of magnitude <=d. The same argument applies to adjoining a child symbol, whether or not that child actually exists. Hence every finite instance can use rational codes. Generic rational rational-parametrized points on the unit circle exist by density, and all the final geometric inequalities are strict, so rational approximations to obstacles and a rational general-position perturbation suffice as well.

## Exact constructive diagnostics

See [source/affine_channels.py](../source/affine_channels.py): a separate exact-rational implementation, with rational circle coordinates and q=1000001/1000000. It computes every transverse blocker and every exposed selector contact, then independently tests segment intersection for every vertex/obstacle pair, cross-obstacle pair and vertex-pair visibility. This verifies the line skeleton before the mathematically guaranteed small thickening/general-position perturbation. Arbitrary edge deletions were sampled in the strong product of a complete binary tree and K2.

| tree depth | vertices | edges | used labels | obstacles | skeleton segments | epsilon | exact verification time |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 14 | 20 | 10 | 51 | 66 | 10^-3 | 0.169 s |
| 3 | 30 | 53 | 14 | 124 | 158 | 10^-8 | 2.107 s |
| 4 | 62 | 116 | 14 | 177 | 260 | 10^-10 | 8.742 s |

Commands: `python source/affine_channels.py --depth 2 --width 2 --seed 1`, and depth 3 seed 3, depth 4 seed 4. The implementation is a bounded diagnostic, not an exhaustive search or a claim of optimal obstacle count. The proof gives the uniform bound for arbitrary depths and widths held fixed, and the diagnostics independently confirm actual constructions and arbitrary deleted edges at nontrivial depths.

## Multiple affine channels with a shared multiplier: much smaller bound

There is no need for the child-index coordinate in the vertex labels. The affine lemma generalizes to r permitted translations e0_j with the same multiplier q for a pair of labels. All channels have the same limiting height y0. Their transverse centers x0_j=c-s epsilon e0_j/(1+q) are separated by a positive constant times epsilon. Each matching family lies within O(epsilon²) of its center over the common O(epsilon)-strip around y0, while every off-relation pair is separated from every channel by a positive constant times epsilon (finite minimum of nonzero discrepancies). Pick one transverse height below all exposed contacts. At most r+1 disjoint intervals cover all off-channel intersections; they miss all matching channels. At most r selector combs, one per allowed translation, live in their disjoint strips and touch only selected matching lines. Strict thickening and generic perturbation proceed unchanged. Thus the general uniform bound is m+(2r+1) binom(m,2).

For T strong-product K_w, label only by (depth modulo 3, local slot). For same depth residue, q=1 and only translation0 (same node). For different residues, the parent-child orientation is uniquely determined, and the allowable child digits j=1,...,d are the d possible translations with the same multiplier q (or inverse multiplier in reversed orientation). This gives the stronger explicit estimate

    obs(G) <= 3w + 9 binom(w,2) + 3(2d+1)w².

The previous estimate grew quadratically in d; this grows only linearly in d. It still holds for every arbitrary subgraph of the product, not just the full product.

Same-instance compact multiple-channel diagnostic (depth 4, width 2, seed 4, `--compact`): **177 → 63 obstacles**, identical 62 vertices and 116 edges, exact full visibility verification. Used labels 14 → 6 and skeleton segments 260 → 154; elapsed 8.742 → 5.473 s (diagnostic timing only). The theoretical bound is 75 for these parameters.
