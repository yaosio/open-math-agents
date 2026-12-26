# Dense tournament metrics at order three

Ordinary mathematical proofs and a small diagnostic count. These are not a solution to H4.

## 1. Exact state enumeration for the odd circular tournament

Let q=k-1=2m+1 be odd. On the q nonzero letters arranged cyclically, let d_ij=1 iff j is within the next m clockwise positions after i, and d_ji=2. Set d_0i=0, d_i0=3, as usual.

For a nonzero deficit vector x=(x_i), each entry lies in {0,1,2,3}; any two entries differ by at most two. There are exactly

    3*2^q - 2

vectors of range at most one (three possible consecutive-value bands, with constant vectors at levels 1 and 2 counted twice). All are legal for every 1/2 tournament.

For a vector of range two, let L,H be the nonempty sets of positions attaining the low and high levels. It is legal iff every l in L dominates every h in H (d_lh=1), since these are the only pairs whose deficit difference is two. Whenever H is nonempty, L lies among the m consecutive predecessors of any h in H. Its minimal clockwise containing arc therefore has unique endpoints and span ell<=m-1; it is unique since the complementary gap is longer than half the circle. The common out-neighborhood of L is the interval from one past its last endpoint through m past its first endpoint, of length m-ell. This follows by intersecting the out-neighborhoods of the two endpoints; all intermediate members of L contain the resulting interval in their own out-neighborhoods.

For each minimum value 0 or 1, the number of range-two states is

    q * [(2^m-1) + sum_{ell=1}^{m-1} 2^(ell-1)*(2^(m-ell)-1)]
    = q * m * 2^(m-1).

Here q chooses the start of the containing arc, 2^(ell-1) chooses which interior points are in L for ell>=1 (the singleton ell=0 is separate), and 2^(m-ell)-1 chooses any nonempty H in the common out-neighborhood. The remaining positions have the middle value.

Thus the exact number of feasible deficit states is

    3*2^q - 2 + q*m*2^m.

For q=7, this gives 550 states, matching the earlier explicit graph. This allows direct enumeration rather than testing 4^q candidate vectors, but the dominant band states remain exponential. It does not assert that all states can be used in a complete cyclic word.

## 2. Nonzero-rotation quotient gives a simple de Bruijn construction

Let rho be a cyclic permutation of the q nonzero letters fixing 0, q>1. The ordinary order-three de Bruijn graph has ordered-pair vertices and triple-labeled arcs. Quotient by rho and remove the all-zero loop 000. Every remaining edge orbit has size q; every vertex orbit except 00 also has size q. At any nonfixed vertex orbit, there are exactly k incoming and k outgoing edge orbits (choose a representative pair, then choose the missing letter). At fixed vertex 00 there is exactly one incoming orbit a00 and one outgoing orbit 00a, a!=0. Strong connectivity follows from that of the original graph with the self-loop 000 removed, so this quotient graph has an Euler circuit.

Start the Euler circuit at 00 and lift it to an ordinary path W from 00 back to 00, selecting each edge orbit once. Whenever the current pair is not 00, the next physical edge in an assigned orbit is uniquely determined by the current pair. At 00 select any matching representative. The Euler circuit cannot visit 00 internally, since it has only one outgoing edge orbit.

Concatenate q copies rho^j(W), one for each rotation in any order, and insert the omitted 000 arc at any boundary between them. (Here W denotes the emitted edge letters of the lifted path, so inserting the arc emits one 0.) This gives an actual cyclic de Bruijn word: contexts match at 00, every nonzero-label orbit is covered exactly once by all of its translates, and 000 appears once. Unlike quotienting by rotations of the whole alphabet, there is no voltage obstruction at the fixed vertex 00.

## 3. But a single repeated quotient path cannot realize any invariant metric (proved)

Suppose the construction above had discrepancy 3 and fitted a normalized metric invariant under rho on the nonzero symbols. Cut the cyclic word immediately after its unique pure-zero run; equivalently, immediately after the 000 arc. The first translated W then starts at x_i=3 for every nonzero i, because pure 000 uses the full width in every pair 0,i.

The base path W contains one pure nonzero triple aaa for some a!=0: all pure nonzero triples form one orbit. Since W starts and ends at context 00, this run lies entirely among its emitted letters.

For each b!=0,a, the difference of counts of a and b changes by exactly three during that run. Its prefix-difference range within W has width at least three. Write the starting deficit vector of each translated copy in its *base coordinates* (undo its rotation). For each fixed base pair a,b, all copies see the same interval of allowed difference because the metric is invariant under rho, and their internal difference walk is the same as that of W. This interval has width three. Hence all copies must have identical starting difference x_b-x_a: otherwise the union of the translated internal ranges has width greater than three.

The first copy starts uniformly at 3, so every normalized copy must start at a uniform deficit vector (the same conclusion holds in physical coordinates). Since q>1, the first copy ends at the start of another copy without the pure-zero arc between them. Its net deficit change must thus be a constant integer vector.

However W contains exactly one representative of each triple orbit other than 000. The zero-emitting ones number (k^2-1)/q=q+2, and the total nonzero-emitting edges in W number (k^3-1)/q-(q+2)=(q+1)^2. Independently of how orbit representatives were chosen, the sum of the q net deficit changes is therefore

    q(q+2) - (q+1)^2 = -1.

A constant integer vector on q>1 coordinates cannot have sum -1. Contradiction.

**Conclusion:** the simple construction from one quotient Euler path repeated by all nonzero alphabet rotations, with one pure-zero insertion, cannot achieve an invariant discrepancy-3 metric. It can find ordinary de Bruijn words, but a dense-metric solution needs genuinely different lifted paths or larger asymmetry. This does not rule out invariant metrics or independent quotient-based constructions.

## 4. Diagnostic: canonical register cycle offsets

For any balanced cyclic word generated by a register orbit, testing whether some offset vector realizes it in a specified discrepancy metric is a difference-constraints feasibility problem. For prefix counts C_i, let M_ij=max_t(C_i(t)-C_j(t)); the offsets must satisfy s_i-s_j<=d_ji-M_ij. The system is integral and can be tested by exact integer Floyd-Warshall negative-cycle detection.

A small independent in-memory check used the ordinary canonical register f(a,b,c)=(b,c,a+1) on all physical labels, and tested its orbit words against the circular tournament above. For k=4, 5 of 6 orbits fit; for k=6, 3 of 12; k=8, 6 of 22; k=10, 2 of 34; k=12, 3 of 48; k=14, 6 of 66; k=16, 2 of 86; k=18, 3 of 108; k=20, 6 of 134. Thus canonical orbit joining by changing starting offsets alone is a poor candidate for this dense family. These are diagnostic finite checks for this exact register and metric, not universal negative results.

## 5. Deterministic polynomial candidate graph supporting every label

This is a positive construction of a **candidate subgraph**, not an exact-cover solution. Restrict to a specified 1/2 tournament metric on the nonzero symbols. At central deficit x_i=1 any full permutation P of the k symbols is a legal block returning to center (nonzero pair differences have magnitude at most one throughout, and deficits remain in 0..2). Fix one such permutation P0. Every excursion from center back to center can be followed by P0, making it a closed walk based at the same lifted vertex whose past context is the final two letters of P0. Any union of these walks is strongly connected.

Pure triples have the explicit legal 3k excursions from the companion theory note. Any non-pure repeated triple occurs across the boundary of two suitably chosen permutations (including repeated zeros), so O(k^2) two-permutation excursions cover all such triples. It remains to cover all triples of distinct letters with O(k^2), rather than O(k^3), permutation blocks. The following provides a deterministic construction.

Let K=p+1 where p is any prime power, and use the K-element projective line P^1(F_p). The group PGL(2,p) acts sharply 3-transitively: a unique fractional linear transformation carries any ordered triple of distinct projective points to any other. Its order is K(K-1)(K-2). It also contains a cyclic regular subgroup of order K: represent the two-dimensional F_p-vector space by F_(p^2), and let multiplication by a primitive field element act on its one-dimensional subspaces. Projectively its order is (p^2-1)/(p-1)=p+1 and its action on those subspaces is regular.

Choose one oriented circular permutation by listing successive points of this cyclic subgroup. Take its orbit under PGL(2,p), identifying circular words up to cyclic rotation (not reversal). The stabilizer consists precisely of the cyclic rotations, all supplied by the subgroup, so the orbit has (K-1)(K-2) circular permutations. By 3-transitivity every ordered distinct triple occurs in this collection as a cyclic consecutive window equally often, and the total number of such windows is K(K-1)(K-2), the exact number of labels. Hence every such triple occurs exactly once.

For an arbitrary k>=3, choose a prime p with k-1<=p<2(k-1) (Bertrand's theorem), so K=p+1>=k and K=O(k). Delete K-k unwanted symbols from all of the projective-line circular permutations. A consecutive cyclic triple of remaining distinct letters stays consecutive after deletion. Consequently O(k^2) circular permutations of the k desired letters cover every distinct triple (possibly with duplicates).

For each circular permutation choose a linear rotation P and emit PP from central deficit state, ensuring its wraparound triples occur. Follow by the common P0 context reset. Together with the repeated-triple excursions and pure excursions this uses O(k^2) closed walks of length O(k), hence at most O(k^3) lifted arcs/vertices in their union.

**Conclusion:** every dense 1/2 metric has an explicitly constructible, strongly connected polynomial-size lifted subgraph containing at least one arc of every triple label. It can be generated without enumerating exponentially many deficit states. Selecting exactly one arc per label, with balanced degree and connected selected support, is still the substantive problem: the theorem gives a guaranteed label-complete sufficient search subgraph, not an equivalent restriction and not a de Bruijn construction by itself. At K=p+1 the circular permutation decomposition of distinct triples is exact; that decomposition may also serve a future construction which handles repeated labels separately without duplicating the other windows.

## 6. A repeated-only backbone is impossible for dense metrics at k>=17

Section 5 gives an exact decomposition of all distinct triples into balanced circular permutation cycles when k=p+1. It is tempting to solve the repeated triples as a separate Eulerian backbone and insert those balanced cycles at compatible states. The following obstruction shows that this cannot work for large k in a 1/2 tournament metric.

Consider a hypothetical cyclic word containing every triple with a repeated symbol exactly once and no all-distinct triples. Its ordinary repeated-triple graph has diagonal vertices aa, and for each unordered pair {a,b}, offdiagonal vertices ab,ba with exactly the six incident mixed labels

    aab, aba, abb, bba, bab, baa.

There is also the pure loop aaa at each diagonal aa. At each offdiagonal vertex there are two incoming and two outgoing edges, so an Euler tour induces one of two bijections between them. For the pair {a,b}, the two local bijections combine in four ways:

* If both choose direct-through transitions, there are two short diagonal paths aa->bb (emit bb) and bb->aa (emit aa), and an isolated directed 2-cycle of labels aba,bab. This cannot occur in one Euler tour because the induced edge-successor permutation would have a separate component.
* If exactly one is switched, one directed diagonal transition is short (emits the destination twice), and the other is long, e.g. aa->bb emits b a b b. Together they cover the six labels.
* If both are switched, there are two diagonal self loops: aa->aa emits b a a, and bb->bb emits a b b.

Let T be the number of unordered pairs of the long+short type. These contribute 2T diagonal-to-different-diagonal transitions and T long transitions. The remaining pairs contribute 2(binomial(k,2)-T) diagonal self loops, not counting the pure loops.

For k>=4, any visit to diagonal aa between different-diagonal transitions can contain at most one of the mixed self loops: two different such loops emit a at least four times while at least one symbol outside {a,b,c} is absent, violating discrepancy 3. Insertion of the pure loop aaa within the same visit does not change this impossibility. There are 2T visits in the cyclic tour, so

    2(binomial(k,2)-T) <= 2T,
    T >= k(k-1)/4.

In particular at least k(k-1)/4 long transitions are required.

Assume a normalized 1/2 metric on nonzero symbols. Consider a long path aa->bb with both endpoints nonzero, emitting b a b b. It emits b three times and no 0, hence begins with x_b=3 and ends with x_b=0. Every other nonzero letter c outside {a,b} is absent on the path, so the count difference b-c rises by exactly three and must start at the bottom of its allowed interval. Thus x_c=3-d_bc is either 1 or 2, unchanged during the path. Letter a emits once, so its final deficit is at most 2 as well. All nonzero deficits are therefore <=2 after this path. Before another nonzero-endpoint long path can begin some deficit must return to 3; the only action increasing deficits is emitting 0. Consequently these paths must be separated by at least one zero in the cyclic word, in disjoint intervening intervals.

The number of nonzero-endpoint long paths is at least T-(k-1), since only k-1 unordered pairs involve 0. The repeated-triple word has exactly 3k-2 zeros (one for every repeated triple ending in 0, or k^2-(k-1)(k-2)). Hence

    T-(k-1) <= 3k-2.

Combined with T>=k(k-1)/4 this yields k^2-17k+12<=0, so k<=16 for integer k. This proves that a repeated-only backbone with discrepancy 3 cannot exist in any 1/2 tournament metric once k>=17, independently of which tournament is chosen.

Finally, inserting balanced circular permutation cycles into a repeated-only backbone cannot repair this obstruction: each inserted cycle returns to the same full deficit state and context, so deleting all those closed cycles from a purported legal final Euler tour would recover a legal repeated-only backbone. The distinct and repeated parts therefore need to be genuinely interleaved (with unbalanced pieces or other constructions), not merely joined as two separately balanced families. This does not rule out dense metrics themselves.

### General metric variant: long ordered chains are necessary

Let h be the height of the strict poset d_ab=0 restricted to nonzero letters, without assuming all other distances are 1/2. The same long-path calculation yields, after a nonzero-endpoint long transition a->b, x_b=0, x_a<=2, and x_c=3-d_bc for every other nonzero c. For any later nonzero-endpoint long path before another zero, its target d must start at x_d=3. Since no nonzero emission can increase any deficit, this requires d outside {a,b} and d_bd=0. Thus successive nonzero long targets in each interval between zeros form a strict increasing poset chain and there can be at most h of them. The counting argument now gives

    k(k-1)/4 - (k-1) <= h(3k-2).

So every discrepancy-three repeated-only backbone needs h=Omega(k) in its normalized metric. The dense tournament case has h=1. This generalizes the obstruction for the separable backbone strategy; it does not constrain full words whose repeated and distinct triples are interleaved.
