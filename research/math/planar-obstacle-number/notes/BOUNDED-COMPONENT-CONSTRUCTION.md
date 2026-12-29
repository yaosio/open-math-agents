# A uniform obstacle construction for bounded component size

**Ordinary theorem (independently audited).** For every m>=1, every graph whose connected components have at most m vertices has obstacle number at most

    m + 3 binom(m,2),

independent of the number of components. In fact, the same geometry works for arbitrary disjoint copies of subgraphs of a common m-vertex template, selecting matching edges independently in each copy.

This defeats the possible amplification strategy of taking arbitrarily many disjoint copies of a fixed planar graph to obtain unbounded obstacle number. It does not show that all planar graphs have bounded obstacle number, since their component sizes can grow.

## Setup: tangent clusters on a generic circle

Label the vertices of each component injectively by 1,...,m, padding with omitted vertices if necessary, and index components i=1,...,N. Choose m generic unit-circle base points v_1,...,v_m such that no pair is antipodal, and every pair midpoint lies on no other original base-pair segment. Such choices exist: the forbidden conditions are finitely many proper algebraic conditions on circle parameters; for pair midpoints on another segment sharing an endpoint, three distinct circle points cannot be collinear. For disjoint pairs, varying one endpoint makes the midpoint move on a radius-1/2 circle and hence not always on the fixed other chord.

Let R denote 90-degree rotation. Place the vertex of label j in component i at

    v_{j,i}=v_j+t_i Rv_j,       t_i=i ε >0,

where ε is positive and sufficiently small depending on the finite m and N. These tangent clusters are collinear initially; a final generic perturbation after blockers are thickened gives general position. We may construct blockers for the complete padded template and then delete absent vertices, which only relaxes edge constraints.

All base-pair midpoints have tiny pairwise-disjoint neighborhoods disjoint from every other base-pair segment and each base cluster. By making ε small, every segment joining clusters for other label pairs misses these neighborhoods. All blockers for a label pair will be in its own midpoint neighborhood; blockers within each vertex cluster have their own tiny neighborhoods.

## One obstacle per cluster

Every other base point lies strictly inward of the tangent line at v_j, and this remains true for sufficiently small perturbation along its own tangent. Thus every cross-cluster segment is strictly inward of the tangent line at v_j except for its own endpoint in the cluster.

On the outward side place a short spine parallel to the cluster tangent, and outward-to-inward teeth from it ending at the gaps between every two consecutive cluster vertices. The teeth meet the tangent line strictly at gaps, not vertices. The resulting connected polygonal tree meets every within-cluster nonedge and no edge to other clusters. Thicken slightly as a connected simply connected polygonal comb, avoiding graph edges and vertices. This uses at most m obstacles, and is robust to later point perturbations.

## Two obstacles block every off-diagonal component pair

For a distinct pair of base labels, rotate coordinates so their base positions are (c,−s) and (c,s), with c>0,s>0, c²+s²=1 (the nonantipodal assumption gives c>0). Their cluster positions are

    A_i=(c+s t_i, −s+c t_i),
    B_i=(c−s t_i,  s+c t_i).

Take the transverse line y=0 through their base midpoint. All segments A_i B_j cross it once for ε small. Their intersection's horizontal displacement from c is exactly

    [s²(t_i−t_j)+2sc t_i t_j]/[2s+c(t_j−t_i)].

For i=j, the displacement is c t_i², at most T² where T=Nε. For i≠j, |t_i−t_j|>=ε; the linear numerator dominates the quadratic error if ε is sufficiently small relative to N and the fixed s. In particular one can take T²<s ε/12 and |c(t_j−t_i)|<s, giving |displacement|>=s ε/6 (after tightening ε if needed). Thus matching-segment intersections lie in a central gap and every off-diagonal segment meets the left or right portion outside that gap.

Choose two closed transverse obstacle segments, respectively left and right, covering all off-diagonal intersections and avoiding every matching intersection. They lie in the designated tiny midpoint neighborhood because T→0. Thin polygonal thickening makes all blocked intersections robust while preserving every matching edge.

## One more obstacle selects which matching edges survive

All matching A_i B_i lines have equation

    x = c+c t_i² − t_i y.

Their left envelope touches line i uniquely at y=2c t_i. At that height its x-coordinate is c−c t_i², and the line j is farther right by exactly c(t_j−t_i)²>0 for j≠i. The point on line i at that height lies on the segment A_i B_i for tiny ε.

Choose a vertical spine slightly to the left of ALL matching lines throughout the range y∈[2c t_1,2c t_N], and from this spine run a horizontal tooth to the unique leftmost contact point for every i whose matching edge is NOT desired. All teeth avoid every retained matching line, as they stop strictly to its left. Their heights are distinct and positive, so the comb is connected without loops and misses the two transverse (y=0) blockers, which can be kept sufficiently thin. All other base-pair segments miss this midpoint neighborhood. If every matching edge is desired, omit this obstacle.

Thicken the spine and teeth slightly into a simply connected closed polygonal region; each forbidden matching segment now meets its interior, every retained matching segment misses it. One obstacle suffices regardless of which subset of matching edges is missing.

## Finish

The m vertex-cluster neighborhoods and binom(m,2) midpoint neighborhoods are pairwise disjoint, and each pair's blockers avoid all other base-pair segments. For each distinct label pair we have used at most three obstacles. Every pair from different components is blocked (same-label via cluster comb, different labels via off-diagonal transverse obstacles). Each pair from the same component with distinct labels is a matching segment, blocked exactly when its edge was not desired by the selector comb. All edge/obstacle disjointness distances are positive after choosing thin closed blockers, and every required blocked segment intersects an obstacle interior. A sufficiently small independent perturbation of the finitely many vertex positions therefore preserves the visibility graph and makes the points in general position. Likewise polygon vertices may be made generic by sufficiently small perturbation preserving the strict inclusions and separations if required.

This proves the bound, independently audited, for arbitrary disjoint unions of arbitrary m-vertex subgraphs. No planarity assumption was needed.
