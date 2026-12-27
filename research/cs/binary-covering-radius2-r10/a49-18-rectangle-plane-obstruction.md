# Stronger rectangle graph restrictions for zero-centroid 18/31

Let cross-sum representation count r(g)=1+e(g). Define the multigraph on cross positions by making one edge per rectangle (unordered B pair and T pair of same nonzero difference) joining its two cross-collision positions. Then degree at vertex g is C(r(g),2). For distinct g,h, its edge multiplicity c_gh equals the number of unordered pairs of difference g+h inside X_g=B∩(T+g); hence c_gh≤floor(min(r(g),r(h))/2). No loops. Let R=Σ C(r(g),2)/2.

For any subset of vertices H, let C_H be sum of pair edge capacities inside H. Necessarily
   Σ_{g∈H} degree(g)−C_H≤R
and
   Σ_{g∈H} degree(g)≤2C_H + Σ_{h∉H} min(degree(h), Σ_{g∈H} cap(g,h)).
These follow from union count of edges incident to H and available outside degree. Using the necessary top-k subsets suffices for the following exact finite histogram pruning. Zero-centroid 18/31 has e total46, cap9, |S|≥18, |S|≡2 mod4, and Σ e²≥134. Enumerating integer frequency counts for e=1..9 with these and integer R, top-k inequalities leave:
  S18: 1,130→240 histograms
  S22: 497→81
  S26: 162→8
  S30: 33→0
  S34: 1→0
No larger S possible by energy. All remaining cross multiplicities≤8 (max e≤7). Exact arithmetic only, a49_18_rect_degree.py, log and survivors JSON.

## Plane constraint
Every unordered pair of distinct equal-direction pairs within X_g forms an affine2plane P⊂X_g. Let L be its direction. Since B and T+g both contain P, for every h∈g+L one also has P⊂X_h. Thus all four positions g+L have r≥4, and every edge of that shift plane has multiplicity at least2. Conversely for edge g,h each choice of two equal-direction pairs yields exactly one such physical plane; assign p_F the number of physical planes occurring across the heavy shift-plane F. The same physical plane exists at all four positions of F, so
    C(c_gh,2) = Σ_{F: g,h∈F} p_F.
In particular multi-edges only on edges belonging to some affine2plane of heavy sites.

For any proposed positive r-values, normalize heavy sites (r≥4) greedily to an affine basis and enumerate the rest within its growing span. This enumerates every possible affine relation configuration once up to GL, allowing arbitrary heavy-site labels. Record only the affine4-point plane incidence list F. For each, if an edge is outside every F then its cap falls to1. Otherwise enumerate possible nonnegative integers p_F with Σ_{F∋edge}p_F ≤ C(cap_edge,2); edge sums must be in {C(c,2):2≤c≤cap} or0. For nonzero sums c is forced. For zero sums edges are optional 0/1. Bound total edges among degree≥3 vertices using forced edges and their remaining degree capacities; at least (sum high degrees − number of degree1 vertices)/2 edges are necessary. The replay a49_rect_planes.py excludes six of the eight S26 histograms, with all candidate affine configurations accounted for. The last two are cross multiplicities r=[6,6,6,6,4,3] (plus21 vertices of r2) and [6,6,6,6,4,4] (plus20 vertices of r2).

## Finish S26 analytically
A six-element set X_g has affine rank3,4 or5. Rank4 or5 has affine relation space dimension≤1, so at most one affine2plane. Rank3 is a six-element subset of an affine3flat, missing two points. Its three contained affine2planes have exactly the three direction planes containing the difference of the missing two points (each of those directions has precisely one plane disjoint from the missing pair). These three directions together cover all eight elements of that 3-space. If X_g has these three planes, the corresponding shift planes g+L force at least eight sites with r≥4. But either remaining histogram has at most six. Therefore every r6 intersection has at most one physical plane. An r4 intersection also has at most one plane, and an r3 intersection none.

Hence heavy shift planes with positive p_F are vertex-disjoint, each with p_F=1. With at most six sites there is at most one such plane. Across the six degree≥3 vertices, each edge has multiplicity≤1 except the six edges of one 4-point plane, which have multiplicity at most2 (binomial equation). The total internal edge multiplicity is at most C(6,2)+6=21. Yet the first histogram needs at least24, and the second at least26, as computed from high-degree stubs and available r2 leaves. Contradiction in both.

Therefore the zero-centroid 18/31 cut must have odd support S18 or S22 only, cross multiplicity≤8. This is a substantial narrowing, but not full impossibility. All arguments are integer arithmetic and small finite affine configurations, no random search.
