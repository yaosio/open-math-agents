# Two exact obstructions to straight conversion of segment/track layouts

These are lower bounds for PARTICULAR geometric placements, not for the underlying graphs. Both underlying graph families are known to admit one-obstacle representations.

## 1. A pure three-direction segment representation whose natural dual needs n−1 obstacles

Take graph K_{2,n}, hubs a,c and independent vertices b_i. In the primal plane use the following closed segments on their indicated supporting lines:

* a: y=0, x∈[−n,−1];
* c: y=2x, x∈[1,n];
* b_i: y=x+i, x∈[−i,i], for 1≤i≤n.

Each b_i meets a at x=−i and c at x=i. The hubs meet as supporting lines at x=0 but their segments do not touch; the b_i segments are parallel and disjoint. Thus this is a PURE-3-DIR representation of K_{2,n}. It is even a contact representation because each b_i meets a and c at its endpoints.

The natural slope-intercept dual maps a to (0,0), c to (2,0), and b_i to (1,i). Its straight edges form a plane drawing with n−1 nested quadrilateral bounded faces, one between each pair of consecutive b_i,b_{i+1}. The open nonedge segment b_i b_{i+1} lies in the corresponding bounded face and in no other face. An obstacle must avoid every graph edge; connectedness prevents it from visiting two distinct faces. Thus any obstacle drawing retaining these positions requires at least n−1 obstacles. Arbitrarily small generic perturbations preserve the planar embedding, the nonedge containment and general position.

This refutes the shortcut "take the supporting-line dual of any three-direction segment representation and place boundedly many obstacles there." It is not a lower bound for the actual obstacle number of K_{2,n}, which is 1 by the bipartite planar theorem. A different convex point placement (both hubs consecutive, all b_i after them) has a single outside face meeting every nonedge, as the exact controls confirm.

## 2. Nested radial tracks

Let G be disjoint triangles T_1,...,T_k, with three independent tracks each listing one vertex per triangle in the order 1,...,k. All three track-pair matchings are order-preserving. Put the three track classes along three rays at equal angular separations, with the vertices of T_i at common positive radius r_i strictly increasing. Then T_i forms a strictly nested triangle; the nonedge between consecutive-radius vertices on any ray lies entirely in the open annulus between T_i and T_{i+1}. Connected obstacles avoiding the triangle edges cannot hit two distinct annuli. At least k−1 obstacles are therefore forced in this layout; the argument survives sufficiently small generic perturbations.

The graph is also PURE-3-DIR (take three intersecting segment directions within each triangle, using tiny separated copies). Its actual obstacle number is at most1 because it is outerplanar. Thus radial/parallel-track projection methods that enforce nested cross-track triangles cannot directly establish a bounded planar obstacle number.

Credit: independent collaborating agent supplied the nested radial-track obstruction.

## 3. Forests can be trapped by crossings alone; all parallel-track order flips

For a gadget at height h, put centers p=(0,h+1),q=(0,h−1), left leaves a=(-1,h−1),b=(-1,h+1), and right leaves c=(1,h−1),d=(1,h+1). In the slope-interval model (the dual of supporting-line segments), assign p,q the reciprocal-slope interval [-2.1,2.1], a,d [1.9,2.1], b,c [−2.1,−1.9]. Exactly the four edges p-a,p-c,q-b,q-d occur. The primal model is line y=x_t X+h_t, segment abscissa X in the negative reciprocal-slope interval. In the dual, left spokes cross, right spokes cross, and the four portions enclose a Jordan lens containing the whole open missing segment pq. No true graph cycle is involved. Repeat far apart to force as many obstacles as copies in the canonical dual placement.

This can be strengthened to arbitrary reordering of the three parallel class tracks and independent reversals: use all twelve gadget types (which class is center; whether the two leaves on each other class agree or reverse the center-pair order), repeat each type N times, separate vertically. Each two-star gadget can be given actual segment intervals by taking center intervals spanning their two prescribed leaf slopes and tiny leaf intervals around their one assigned center slope, avoiding other slopes by generic offsets. Far-apart groups ensure no intergadget edges. Whatever class is placed in the middle and whatever its and the other classes' reversals, one gadget type has crossed spokes on both sides of the middle track. Each of its N forced lenses meets the middle track only on its own pq interval, so its trapped nonedge cannot share an obstacle with any other. This is robust under small generic perturbation. Underlying graphs are forests; no unrestricted lower bound claimed.

Credit: independent collaborating agent supplied the two-star and all-reversals parallel-track construction.
