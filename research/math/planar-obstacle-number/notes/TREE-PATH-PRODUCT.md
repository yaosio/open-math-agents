# Uniform obstacle number for bounded-degree tree × unbounded path products

**Ordinary theorem, independently derived by helper (verification by root).** For fixed d,w, arbitrary subgraphs of T strong-product P strong-product K_w, where T has maximum degree d and P is an arbitrarily long path, have obstacle number bounded independently of |T| and |P|. This has both unbounded treewidth (grid subgraphs) and exponential local growth (tree subgraphs). It bypasses the periodic scalar affine-equality obstruction by using thin _bands_ rather than exact equality.

Root T, child indices j=1,...,d. Write the path coordinates p=0,...,N. Choose rational q>1 so close to 1 that (q-1)N<1/10, with reduced denominator greater than d so that the rational-root argument ensures injective tree codes A(root)=1, A(child_j)=q A(parent)+j. Choose L positive so large that
* L times every nonzero |A(x)-A(y)| exceeds 10(N+1);
* L times every nonzero |A(y)-qA(x)-j| exceeds 10(q+1)(N+1).
These are finite sets of positive numbers; omit an empty constraint. A zero relation A(y)=q A(x)+j identifies exactly a true child j by polynomial uniqueness.

Use scalar index a(x,p)=L A(x)+p. It is injective across distinct (x,p), and for each possible tree parent-child pair with digit j,
   
    a(y,p')-q a(x,p)-Lj = (p'-p)-(q-1)p.

For a prescribed path offset r∈{-1,0,1}, this discrepancy is within [r-.1,r+.1] exactly for the correct tree relation and path offset; all incorrect pairs are separated from this band by a positive margin (other path offsets differ by at least .9; wrong tree relations by choice of L). In particular we can choose the larger band [r-1/4,r+1/4] for strict separation. If the orientation is reversed, divide by q and negate, preserving strict separation. The affine transversal from BOUNDED-TREEWIDTH-DEGREE.md with y0=s(1-q)/(1+q) now separates the entire narrow correct band from incorrect intersections to first order, for sufficiently small tangent scale epsilon. Two blockers suffice, no individual selector for pairs within this band.

Use labels
    (tree depth mod3, child digit, path p mod3, local slot, S_-1,S_0,S_1),
where S_r is the subset of slots in the parent tree node at path coordinate p-r adjacent to this vertex. Missing slots, nonexisting path coordinates and root parent take empty sets. There are at most m=9(d+1)w 2^{3w} labels. Different tree depth residues determine parent-child orientation uniquely; path residues mod3 determine the only permissible relative offset r∈{-1,0,1}; the child label determines j and whether the parent slot belongs to S_r. If it does, the entire admissible band consists exactly of valid graph edges, with arbitrary deletions encoded in S_r; if not, the label pair has no edges at all. Choose q close enough to 1 to keep designated points in protected midpoint neighborhoods for the finite collection of bases.

For equal tree-depth residues, only same-tree-node edges are possible; their path offsets r∈{-1,0,1} are again fixed by the two path residues. The allowed difference a(x,p')-a(x,p)=r is exact, and distinct tree nodes cannot satisfy it by the L separation. Use the previously proved fixed-offset lemma including arbitrary edge selection. Same labels independent because tree-node, path and local-slot equality would mean the same vertex. All same-label pairs blocked by cluster combs. Thus

    obs(G) <= m+3 binom(m,2),
    m=9(d+1)w 2^{3w}.

The bounded-degree restriction applies to T, not the original graph. In particular if H has bounded treewidth and bounded degree, by its bounded-degree tree-partition H embeds in T strong-product K_w; hence arbitrary subgraphs of H strong-product P also have uniform obstacle number.

## Limitation

This does not yet prove the planar conjecture: the planar product-structure theorem uses a treewidth-three factor that need not have bounded degree or even bounded tree-partition width. In fact a bounded-degree planar family may require unbounded degree/treewidth/complete-factor tradeoff in such a product (https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i2p51). The theorem genuinely handles large-width products, but not every planar graph.

## Alternative larger-q two-transversal method (same conclusion)

One can also use integer radix q>D very large, a(x,p)=A(x)+eta q^h p at depth h, eta extremely small. Then a(x,p)/q^h lies in [1,1.02] for q>100D+1 and eta N<.01. A parent-child discrepancy a(y,p')-q a(x,p)-j is eta q^(h+1)(p'-p), so a desired offset +1 is precisely characterized by lying in [.75 eta q a(x,p),1.25 eta q a(x,p)] after the correct tree-digit relation is enforced; offset -1 uses the negative band. All incorrect tree relations remain excluded if eta is so small that all path terms and multiplier corrections are <1/4 of unit radix separation. Each side of the band is tested by one affine transversal with multiplier q±C eta q and translation j, rather than a shared transversal. For same-tree path edges replace q by 1 and j by 0. Path offset0 is exact equality. Both designated base points avoid other chords because they can be chosen close to the parent endpoint (q large) or midpoint (same-tree edge); their separation is nonzero, and epsilon can be chosen arbitrarily small after eta. This is a different, more flexible proof strategy, but the single-band near-1 proof above is simpler.

## Major strengthening: REMOVE the degree restriction, and allow any fixed number of path factors

The helper independently derived the following stronger theorem, checked by the root. For every fixed w and ℓ, arbitrary subgraphs of

    T strong-product P_1 strong-product ... strong-product P_ℓ strong-product K_w

have uniformly bounded obstacle number for ANY finite tree T, with no degree bound. The strong product of arbitrary trees is not claimed (two stars already contain arbitrarily large complete bipartite graphs, whose arbitrary subgraphs need not have bounded obstacle number).

Let p_i=0,...,N_i. Number children 1,...,D in rooted T. First choose a large integer q>D so the q-related protected transversal points are near the parent endpoints, as in BOUNDED-TREE-PARTITION.md. At tree depth h define the integer suffix S_x by S_root=0, S_child=q S_x+j, so 0<=S_x<q^h. Choose algebraically independent real numbers r_1,...,r_ℓ>1 sufficiently close to 1 that

    prod r_i^N_i < 1+1/(2D)  (D>=1),

and all products prod r_i^delta_i (|delta_i|<=1) are sufficiently close to 1 to preserve the midpoint exclusions, and q times these products preserve the parent-endpoint exclusions. For D=0 there are no tree moves and the latter constraint is unnecessary. Such numbers exist in any open box, since countably many zero sets of nonzero rational polynomials do not fill a real open box. Put

    A_x = R q^h + S_x,
    a(x,p) = A_x prod r_i^p_i,

where R is a large positive integer to be chosen. Distinct tree codes A_x are integers with unique depth/address, and distinct (x,p) have distinct scalar codes by algebraic independence.

For a child relation and prescribed path displacement vector delta in {-1,0,1}^ℓ, let Q=q prod r_i^delta_i. The discrepancy is

    a(y,p')-Q a(x,p)
      = R [q^h_y prod r_i^p'_i - q^(h_x+1) prod r_i^(p_i+delta_i)]
        + [S_y prod r_i^p'_i - q S_x prod r_i^(p_i+delta_i)].

The first bracket vanishes exactly when h_y=h_x+1 and p'=p+delta. This is an identity of Laurent monomials of algebraically independent reals with rational integer coefficients, so any different exponent vector or depth makes it nonzero. For the finite graph choose R so large that every nonzero first bracket times R dominates the absolute suffix term plus D+2. Then such pairs are far outside [1,D+1/2]. When the prefix vanishes, the entire discrepancy is

    prod r_i^p'_i (S_y-q S_x).

The integer suffix difference lies in [1,D] exactly for a true child, by unique radix expansion at the known next depth. Then the discrepancy is in [1,D+1/2); otherwise the integer is <=0 or >=D+1, yielding strict separation. This single wide band has no dependence on D in the number of obstacles.

For an affine multiplier Q>0 and any entire finite discrepancy band separated by a positive gap from all other pair discrepancies, the tangent-transversal formula gives first-order x-c = -s epsilon (b-Q a)/(1+Q) at y0=s(1-Q)/(1+Q). Thus a wider gap that contains exactly the permitted band can be cut with two transverse blockers. Q here is fixed after choosing r_i, can be large, and protected points exist as explained above. Reversed orientation divides Q and discrepancy by Q and negates the latter, preserving separation. No selector is required for vertical pairs if their arbitrary deleted edges are encoded into child labels.

For horizontal (same-tree) label pairs, Q=prod r_i^delta_i is close to 1. Exact equality a(y,p')=Q a(x,p) occurs exactly when x=y and p'=p+delta, by algebraic independence and the integer distinct codes A_x. Apply the affine selector to arbitrary deleted matching edges.

Label each vertex by (depth mod3, all ℓ path residues mod3, local slot, exact subset of parent slots × relative path offsets to which it is adjacent). There are

    m=3^(ℓ+1) w · 2^(3^ℓ w)

labels, regardless of D or size of factors. Distinct residues determine the unique permissible orientations/path displacements. For tree step, the child subset states whether the whole discrepancy band is admitted (all admissible pairs then exactly edges); if not, a single blocker rejects all pairs. For same-tree relation, use the exact affine selector allowing edge deletion. Same-label vertices cannot be adjacent. All pair neighborhoods are separate from vertex clusters and other base-pair corridors; choose epsilon arbitrarily small after all finite parameters. General position by strict perturbation.

Therefore

    obs(G) <= m+3 binom(m,2)

for every arbitrary subgraph of the displayed product. For ℓ=1, m=9w 2^(3w). For ℓ=0, this recovers bounded tree-partition width without any max-degree assumption. This proof is infinite-class and does not rely on finite ranges. Its main limitation is that **the bounded-treewidth factor of the actual planar product theorem is not necessarily of bounded tree-partition width**. Even a wheel shows why one cannot replace the factor with a tree and finitely many paths at fixed clique width: all neighbors of the hub lie in at most 3^ℓ path-coordinate boxes and its tree neighbors; different tree-neighbor branches are disconnected after removing the bounded number of vertices in the hub's own tree-index box, so a rim cycle of unbounded size cannot fit. Thus the full planar conjecture still needs a more general graph representation.

## Further finite-radius ancestor generalization

Let T^{anc,b} be obtained from a rooted tree by adding edges between an ancestor and a proper descendant at distance at most b (no edges between different branches). For fixed b, w, ℓ, arbitrary subgraphs of T^{anc,b} strong-product P_1 ... strong-product P_ℓ strong-product K_w have uniform obstacle number, even when T has arbitrary branching and depth.

Use tree depth modulo 2b+1, so a pair of labels at different residues determines a unique signed possible ancestor distance h with 1<=|h|<=b. Include in each label the actual adjacency subsets of ancestor slots at every distance h and relative path offset vector. In the dominant-prefix proof replace q by q^h in the multiplier Q=q^h prod r_i^delta_i. When the prefix cancels, S_y-q^h S_x is an integer in [1,q^h-1] exactly when x is the ancestor h steps above y, by radix quotient and known depth difference; any skipped invalid digit sequence cannot occur among actual tree nodes. Other integers are <=0 or >=q^h. Choose path factors even closer to 1, product r_i^N_i<1+1/(2q^b), so the same strict wide-band separation holds. q^h is large but each designated protected point remains near the appropriate endpoint. For same-depth labels the horizontal equality selector is unchanged. This gives at most

    m=(2b+1) 3^ℓ w · 2^(b·3^ℓ w),    obs<=m+3 binom(m,2).

For b=0 only horizontal matching relations remain. In particular, all graphs of bounded treedepth (subgraphs of the closure of rooted forests of bounded height) crossed with any fixed number of unbounded paths and a fixed clique factor have a uniform bound. This is not a proof for all bounded-treewidth graphs, whose necessary ancestor jumps can be unbounded. All arguments use finite sets of unequal polynomial expressions; algebraically independent reals can be replaced by sufficiently nearby rational numbers for any finite graph, preserving every strict inequality and all required identities.

## Exact arithmetic checks for the unrestricted-degree and ancestor products

[radix_product_check.py](../source/radix_product_check.py) implements the dominant-prefix arithmetic with rational path factors having separate prime denominators, computes a strictly sufficient R from the smallest nonzero prefix discrepancy, and checks every ordered pair whose labels allow an orientation. These checks are separate from the geometric skeleton verifier, which is in affine_channels.py.

* Eight-child star × P5: 45 vertices, 1,780 exact label-oriented pair tests, 176 admissible directed pairs; 0 mismatches, 0.006 s.
* Complete ternary depth-2 tree, ancestor radius 2 × P4 × P3: 156 vertices, 18,564 exact pair tests, 2,224 admissible pairs; 0 mismatches, 0.073 s.

The group labels carrying deletion subsets merely reject an entire admissible band when the desired edge flag is absent; exact selector checks already tested arbitrary deleted horizontal matchings in the previous affine diagnostic. These experiments are illustrative independent arithmetic checks, not proof by finite enumeration.
