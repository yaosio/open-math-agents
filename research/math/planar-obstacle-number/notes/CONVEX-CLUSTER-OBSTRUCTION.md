# Robust obstruction for convex clustered PURE-3-DIR orders

**Ordinary theorem with finite exact base certificate, independently audited.** For every N>=1 there is a planar PURE-3-DIR graph with a specified three-direction segment representation such that every strictly convex point placement which keeps the three direction classes in contiguous circular blocks, and preserves or reverses each specified supporting-line order independently, requires at least N obstacles. Permuting the circular order of the three classes does not help.

This is not a lower bound on the graph's unrestricted obstacle number. The obstruction specifically rules out assigning PURE-3-DIR classes to three convex arcs in their natural directions' orders, even with arbitrary choice of convex coordinates and reversals.

## 1. A 12-vertex base gadget, exact segment and planar certificates

Source/convex_cluster_certificate.json includes the following actual segments (a,b,l,r means line y=a x+b, l<=x<=r):

    (0,-4,-8,4), (0,3,4,12), (0,5,2,9), (0,12,-4,10),
    (1,-5,-1,4), (1,2,-13,-5), (1,3,-8,15), (1,15,-6,6),
    (2,-9,-2,12), (2,4,-10,2), (2,10,1,5), (2,13,-11,14).

Indices 0..11 are grouped into the three directions, each in increasing intercept order. Exact rational intersection calculation gives the 18 edges listed in the certificate. A connected orientable rotation system with eight faces is provided, checking 12−18+8=2, so the graph is planar (not just a heuristic planar test). All three classes have an edge to either other class.

For each of the eight reversal patterns, there is a cross-class nonedge trapped in bounded faces in EVERY strictly convex realization of that circular order:

    reversals  trapped nonedge   same-class-pair separator edge
    000        4,11              4,8
    001        2,9               0,8
    010        3,8               0,8
    011        2,9               0,8
    100        4,9               4,8
    101        5,10              4,8
    110        2,4               0,4
    111        5,8               4,8

The exact verifier source/convex_cluster_certificate.py constructs and checks the accompanying gap certificates using ONLY cyclic order. Here is why those certificates imply the claim.

Each present edge is a full chord of the convex hull. Any face contained in the convex hull lies wholly on one side of its line. A path from a point in a nonedge's open chord to the unbounded face must leave the convex hull through some open hull gap (a consecutive vertex pair that is a nonedge); vertices and present hull edges cannot be crossed. For each such gap, our certificate displays a present edge whose chord separates the ENTIRE open trapped nonedge from the open gap, as established by cyclic side signs of their endpoints. A present hull side is of course already forbidden. Thus no path from the trapped open chord to the exterior can avoid graph edges. This is a sufficient order-only trap certificate, independent of crossing-point order or projective coordinates. We do not assert that every trapped chord admits this simple certificate.

## 2. Amplification preserving actual PURE-3-DIR representability

For each of the eight global reversal patterns σ, create a group of 2N−1 translated copies of the base gadget. The trapped chord type (u,v) for this σ uses two direction classes i<j (slopes i,j in {0,1,2}). Choose a translation vector w=(wx,wy) so that the supporting-line intercept increments

    Δ_b=wy−b wx   for b=0,1,2

are nonzero, and their signs for the two designated classes become opposite AFTER applying the reversals σ_i,σ_j.

If the two reversals differ, take w=(0,1), giving both increments positive. If they agree, take wx=1 and wy strictly between i and j, avoiding integer slopes, giving opposite increments. Choose a large enough scale T so that the copies translated by gTw, g=1,...,2N−1, are disjoint as primal segment sets (hence have no cross-copy edges), and so every copy occupies a contiguous intercept-order block in each direction. Place the eight groups at still larger vertical translations, making their primal segment sets disjoint and their intercept-order blocks separate in every class.

The resulting graph is a disjoint union of planar gadgets, so planar, and the construction is itself a genuine PURE-3-DIR segment representation. The specified orders are the actual intercept orders of these segments, not arbitrary incompatible orderings.

Consider any proposed strictly convex obstacle drawing respecting these direction-class blocks and any reversals. Of the six circular permutations of class labels, each is a cyclic rotation of order (0,1,2) or its reverse. Reflecting the plane reverses the entire circular order without affecting obstacle counts; reversing all three internal orders is accounted for among the eight patterns. Thus reduce to a canonical circular class order and some σ.

In that group's odd-numbered copies choose the σ-trapped nonedge (u,v), giving N test segments. Every point on its open segment not on an edge belongs to a bounded face even of its own copy, and adding other disjoint-copy drawings cannot open any previously blocked route to infinity. Thus none of these nonedges meets the outside face of the full edge drawing.

For any two successive odd copies, the intervening even copy has a present edge (from the table) between the same two direction classes. In these two classes, copy blocks appear in OPPOSITE order after σ, by the choice of translation. Consequently the separating edge has one target nonedge's two endpoints on one open cyclic arc between its endpoints, and the other target nonedge's two endpoints on the other arc. This holds for every pair of odd copies by choosing any even copy between them. In any strictly convex realization, their entire open segments are on opposite sides of the separating edge chord.

Since both trapped segments lie in bounded faces, an obstacle avoiding all edges cannot connect them by going out around the convex hull. Crossing the separating supporting line inside the hull would cross the present full chord itself. Therefore the N nonedges have pairwise disjoint sets of possible obstacle faces and require at least N connected obstacles.

## Scope

This is a structural obstruction to the **convex contiguous-class conversion with prescribed segment orders**, for all coordinate choices and independent order orientations. The base certificate is small (12 vertices) and the amplification is uniform; it is not a sequence of arbitrary finite tests. It does not preclude a different PURE-3-DIR representation of the same abstract graph, nonconvex placements, or rearranging/interleaving the direction classes. In particular it is not a counterexample to the Left To Solve planar obstacle conjecture.

## 3. Bounded splitting into more convex arcs does not help

The same construction rules out any fixed bound B on the number of contiguous sub-blocks into which each intercept order may be cut, with arbitrary cyclic permutation of all resulting sub-blocks and independent reversal of each. To see this, build more than 3(B−1) copies of the entire amplified eight-group construction ("macro-groups"), translating each by successively larger vertical amounts so every macro-group is contiguous in every original intercept order, and the primal segments from different macro-groups are disjoint. This is still a PURE-3-DIR representation of a planar disjoint union.

There are at most 3(B−1) cuts in the three original orders. Each cut can split the interior of at most one macro-group. Some macro-group is therefore unsplit in all three direction classes. Restrict any proposed convex drawing to that macro-group. Even after arbitrary permutations/reversals of all sub-blocks, its three original direction-class subsets now occur as three contiguous circular blocks, each with its original order or reverse. The preceding obstruction forces at least N obstacles for this induced drawing. Restricting a full obstacle representation preserves a representation of the induced subgraph, so at least N were required in the full drawing as well.

Consequently allowing boundedly many ordered arcs per original direction, rather than just one, cannot salvage the fixed-order convex conversion. The representation still needs either genuinely unbounded reorderings/interleavings or a different geometric approach. This is not an unrestricted graph obstacle-number claim.
