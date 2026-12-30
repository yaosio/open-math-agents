# Global switching and endpoint tests, Dec 30
No 100-word construction and no improvement to the numerical upper bound is claimed here.

Published bounds: Östergård (2000), as tabulated at https://aeb.win.tue.nl/codes/23codes.html, give mixed N(1,6,3)<=74, N(2,5,3)<=54, and A3(6,3)<=38. Hence a hypothetical 111-word ternary length-seven distance-three code has exactly 37 words of each color on every coordinate. The corresponding 105 endpoint uses Lyons' reported cap70, which remains under review, not an unconditional premise.

## Cyclic switching
Puncture one coordinate. The resulting distinct tails have mutual distance >=2; edges at distance2 must have different erased trits. Orient each edge cyclically 0->1->2->0. Rotating the erased color +1 on a successor-closed union S is valid: any edge joining S to its complement that could become monochromatic would have been an outgoing arc. In the SCC condensation DAG, each SCC can be isolated as the difference between two successor-closed sets. At 111, all valid colorings must have color counts 37/37/37. Thus each SCC contains equal masses of all three colors.

More generally write ell=N-B, u=min(38,N-2ell) using a valid mixed two-color cap B. For each SCC K, delta_K(a)=count_K(a-1)-count_K(a). Every successor-closed S satisfies ell-n_a<=sum delta_K(a)<=u-n_a. For an antichain A in the SCC DAG, the union U of strict successors is closed, as is U union any subset of A. Thus sum_{K in A}|delta_K(a)|<=u-ell; summing over colors shows at most floor(3(u-ell)/2) imbalanced SCCs in an antichain. This is 18 at N=100/B=74, or 12 conditional on B=70. Maximum/minimum closed-set weights are separable via min-cut. Every weak component permits arbitrary permutation of colors, so sum over weak components of (max count-min count)<=u-ell.

At 111, every bicolor component balances. For a distinct coordinate j and color s, define Delta_K(s)=count_K(i=a,j=s)-count_K(i=b,j=s). All pair cells <=17, since the complementary mixed 2x2 block has 37+cell words and cap54. Independent bicolor switches imply sum_K |Delta_K(s)|<=34-n_ij(a,s)-n_ij(b,s)=n_ij(c,s)-3. This is stronger than port saturation.

For target color a, T_a is the set of vertices not color a with no adjacent vertex of color a. It induces a bipartite graph, and any independent set therein can recolor to a. Thus |T_a|-maximum_matching(G[T_a])<=u-n_a, a global necessary inequality.

## Weighted Hall constraints at 111
For an independent target word set T, let B(T) be all words within distance <=2 of at least one of its elements. Replace the selected blockers in B(T) with T. Any feasible 111-code is globally optimal for weight w(x)=1+1_{x_i=a}: a smaller code has weight <=110+38=148; size111 has 111+37=148. Thus sum of selected weights in B(T) >= sum weights in T. For any two-color slice of a 111-code, its size74 saturates the published cap. For T wholly in that slice, unweighted blockers within the slice must number at least |T|. Weighted optimality of the slice *is not assumed* (it need not hold for arbitrary 74-word mixed codes).

## Diagnostics
The 111 root-conditioned three-point PSD outer approximation (95 orbit variables) with balance, signed ports, double blockers, capped mixed boxes, weighted pair Hall inequalities and integer-vector PSD cuts was numerically feasible to the stopping tolerance. This does not establish actual feasibility or a new bound. The all-box formulation uses the complete published mixed caps for total length <=7. No numeric failure or floating-point "proof" claimed. Files are reproducible diagnostics; the source uses integer cut coefficients.
