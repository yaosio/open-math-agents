# No degree-eight diameter-two extension preserving the Hoffman–Singleton graph

**Ordinary mathematical result (not Lean-formalized):** no graph with at least 58 vertices, maximum degree 8 and diameter at most 2 contains the Hoffman–Singleton graph as a subgraph. This excludes a natural construction family, not unrestricted graphs. The 50-vertex Hoffman–Singleton graph H is 7-regular, triangle-free and has exactly one common neighbor for any distinct nonadjacent pair (Moore graph). Its explicit construction is documented at https://web.mat.upc.edu/francesc.comellas/old-files/delta-d/desc_g/desc_g2.html . The argument below uses only these properties, not labeling.

## Reduction

Suppose such a supergraph has 50+m vertices. Necessarily 8-regular: a vertex of degree at most 7 can reach at most 57 vertices within distance two. If an added edge joins two old vertices u,v, both have their eighth incident edge used up and neither has a new neighbor. From u a new vertex can then be reached within two steps only through one of its seven original H-neighbors (each supplies at most one new neighbor). This reaches at most seven new vertices, contrary to m>=8. Hence H must in fact be induced, and every old vertex receives exactly one edge to a new vertex.

Let the m new vertices induce Q. Old vertices partition into classes S_i attached to new vertex i. Write h_i=deg_Q(i), so |S_i|=8-h_i and sum h_i=8m-50. Distinct new vertices cannot share an old neighbor; hence Q has diameter at most 2. Every old u in S_i must have a neighbor in each of the m-1-h_i classes indexed by nonneighbors of i in Q. This follows because to reach a nonneighbor new vertex j, the only possible two-step path is through an old neighbor in S_j. As u has 7 old neighbors, h_i >= m-8; this also holds for empty classes, whose h_i=8. Therefore m^2-16m+50<=0, ruling out m>=12. For m>=10, Q cannot have a leaf: the leaf's neighbor would have to be universal (degree m-1>8).

For every i, the union of the closed H-neighborhoods of S_i covers all old vertices except possibly those in classes at neighbors of i. In particular
  |N_H[S_i]| >= 50 - sum_{j adjacent i} (8-h_j).

## Concentrated overlap lemma

For a class S of size s, set r_v=|N_H[v] intersect S| and delta=8s-|N_H[S]| = sum_{r_v>0}(r_v-1). Every pair of vertices of H has at least one common closed-neighborhood point, so sum_v binom(r_v,2)>=binom(s,2). If max r_v <= k, the left side is <= (k/2) delta.

In the cases below each old vertex of S needs at least six distinct other colors, so has at most one old neighbor within S. Hence any r_v>=3 has center v outside S, and its r_v elements in S are pairwise nonadjacent by triangle-freeness. If r_v=k>=3, any other closed-neighborhood center meets this k-element block in at most one element (uniqueness of the common neighbor of nonadjacent vertices). Each of the k(s-k) cross pairs between the block and S outside it needs a common closed-neighborhood center other than v. Every such center having one block member covers exactly r_w-1 such cross pairs and contributes that much to delta. Consequently delta >= (k-1)+k(s-k).

Three implications:
* s=7 and delta<=7: max r_v<=5 contradicts 21<= (5/2)delta; max r_v=6 contradicts delta>=11. Thus all 7 elements are neighbors of one hub v outside S.
* s=6 and delta<=10: if max r_v<=3 then 15<=1.5 delta forces equality throughout, hence all nontrivial r_v=3 and each pair has exactly one common closed-neighborhood center. For a fixed element of S, its 5 pairs would be partitioned into sets of size 2, impossible. If max r_v=4, delta>=3+4*2=11. Thus at least 5 members share a hub.
* s=5 and delta<=5: max r_v<=3 contradicts 10<=1.5*5; if max r_v=4 then delta>=3+4=7. Thus all five members share a hub.

Every hub adjacent to >=5 members of one class can see at most three distinct colors among its 7 old neighbors. If it is in S_j, then h_j>=m-4. A hub adjacent to all 7 members of a size-seven class sees just one color, and h_j>=m-2. Distinct qualifying classes cannot use the same hub, since each needs at least five of its seven old neighbors.

## Cases

* m=8: Q has 7 edges and diameter 2, so is a star. Its center has class size one and seven leaves have class size seven. At a leaf, h=1 and its old class must see six other colors, and its closed-neighborhood union must cover >=49 old vertices, giving delta<=7. Each leaf requires a hub seeing only one color, which forces h_j>=6: only the star center qualifies, with one old vertex. The seven disjoint leaf classes cannot share a hub.
* m=9 with min degree 1: Q has 11 edges and must have a universal center of degree 8. The three additional edges among the eight leaves touch at most six of them, leaving a leaf. The center class is empty; this leaf's size-seven class must cover all 50 old vertices, delta<=6. Its hub sees only one color and needs h_j>=7. No leaf has degree >4, and the only eligible center has no old vertices.
* m=9 with min degree >=2: sum h_i=22, excess above the baseline 2 is 4; at least one degree-two class exists. Such a size-six class needs six other colors and has coverage >=50-2*6=38, delta<=10. Each requires a distinct hub whose class has degree >=5. At most one such class exists (it consumes >=3 of the 4 units of excess), has size <=3, and there are at least seven degree-two classes. Impossible.
* m=10 with min degree 2: sum h_i=30, excess above baseline 2 is 10. Each degree-two class has size six, needs seven other colors, and coverage >=38, delta<=10. Each requires a distinct hub in a class with h_j>=6. Let b be the number of such high-degree classes: b>=1, each consumes >=4 excess and has size <=2. At most b+(10-4b)=10-3b classes have degree greater than two, so at least 3b degree-two classes require distinct hubs. At most 2b hubs are available. Impossible.
* m=10 with min degree >=3: sum h_i=30, so all degrees are three. Every class has size five, needs six other colors and coverage >=35, delta<=5. It requires a hub of degree >=6, impossible.
* m=11: min degree >=3, sum h_i=38, excess above 3 is 5. At least one degree-three class exists; size five, requires seven other colors and coverage >=35, delta<=5. Each needs a hub of degree >=7. Such a class uses >=4 excess, so at most one, with <=1 old vertex; at least nine degree-three classes require distinct hubs. Impossible.

Thus no graph of this size/degree/diameter can contain a Hoffman–Singleton graph, even as a non-induced subgraph. For 58 vertices the narrower star family has exact best 24 missing pairs: hs_class_catalog.cpp catalogs classes of H minus root/with 7 elements, 43 perfect (exactly open H-neighborhoods avoiding root), no deficits 1–3; two disjoint perfect classes at most. To improve 24 requires exactly two such perfect classes, then five classes with deficits 4–7 and total <=23; hs_partition.cpp refutes all 126 disjoint pairs in 7938 recursive nodes. The local search attains 24 with labeled witnesses. This is an independent check on the smallest case. For larger extensions, hs_joint_extension.py checks joint new adjacency and class assignment; m=9,min2 and m=10,min3 exact UNSAT, other cases were bounded unknown before the general argument. The five m=9 star+three-edge patterns also all UNSAT in hs_extension.py.

## Scope

This excludes all supergraphs containing the full Hoffman–Singleton graph. It does not exclude constructions that rewire some of the original edges or graphs unrelated to H.

## General transfer to Moore graphs of arbitrary degree

For a diameter-two Moore graph of degree d and order d^2+1, consider a graph of maximum degree d+1 and diameter two with m>=d+1 added vertices, containing the original graph. Its order > 1+d(d+1), so it is (d+1)-regular. The same argument excludes extra old-old edges, gives one new neighbor per old vertex, a new-only diameter-two Q, and attachment class size d+1-h_i. Every old vertex in class i must see all m-1-h_i nonneighbor colors, hence h_i>=m-1-d. Summing and using sum h_i=(d+1)m-(d^2+1) gives
  (m-(d+1))^2 <= 2d.
Thus all such extensions are reduced to m in [d+1, d+1+floor(sqrt(2d))], with group capacity/cover conditions as above. The concentrated-overlap argument uses the Moore graph's unique common-neighbor property and may strengthen this bound for other degrees. No claim of literature novelty.
