# Signed-port shell restrictions (independent mathematical derivation)
Let C be a ternary length 7 code of distance at least 3. For a point y,
write a=D2(y), b=D3(y). Translate y to zero. A signed port is one
nonzero symbol in one coordinate. Distance-2 codewords are pairs of
signed ports. They form a matching, with no repeated underlying
coordinate pair (same two-coordinate support would imply distance <=2).

For a hole (distance at least 2 from C), start with the complete
7-partite graph with two ports per coordinate (84 edges). For each
D2 edge, forbid three of the four signed pairs on that underlying
coordinate pair: the only possible pair for a D3 codeword is opposite
signs at both endpoints. Because D2 edges are a signed-port matching,
exactly 2a ports now have odd degree: degree-one coordinate loses
2 edges at its used port and 1 at its other; degree-two coordinate
loses 3 at each. Every D3 codeword is a triangle, and these triangles
are edge-disjoint by minimum distance. Their removal preserves parity
so at least a unallocated edges remain. Thus 3b+4a<=84.

For a covered noncenter, normalize the sole nearest codeword to
single nonzero port (i,1). D2 supports avoid i; D3 words must avoid
port (i,1). Delete this port first: 72 edges and 12 odd-degree ports.
Each D2 edge toggles exactly two odd ports to even (in the 6 other
coordinates, initial degrees odd; the same per-coordinate parity
calculation applies). At least 6-a edges remain, so 3b+2a<=66.

An isolated hole has a=7: its distance-2 shell covers its 14 neighbors,
two each, and is a perfect signed-port matching. The underlying simple
2-factor is C7 or C3+C4. The general bound yields b<=18. For C3+C4,
adjacent cycle edges in a D3 support would force contradictory signs
at their common coordinate, so no triangle can lie in either cycle.
Every D3 triangle uses one of the available intra-cycle signed pairs;
there are 3 in C3 and 4+8 in C4, thus b<=15. Consequently isolated holes
have >=9 distance-2 holes, >=18 for C3+C4, since h2=63-3b.

With I7,I34 counts of isolated holes by type and T number of full
affine triples, each isolated hole's matching yields 7 distance-3
codeword pairs (adjacent edges) and 14 distance-4 pairs. Each d3/d4
pair has six common d2 centers. A full affine triple edge in a
distance-2 shell forces its third word into that shell and hence
an underlying triangle. Therefore 7I7+4I34<=6(E3-3T), I34<=6T,
14(I7+I34)<=6E4. Also h^T A2 h=42E3+24E4-51492, so
9I7+18I34<=42E3+24E4-51492. Summing local profile inequalities gives
2E3+E4>=2496 and 5E3+4E4<=15400 (weak compared to earlier LP bounds).

Exact atlas filter: 5045/86389 covered noncenter and 6719/114356 hole
profiles excluded; 11764 of total 216980 (5.42%). Centers unchanged.
Three known99 seeds independently satisfy both cuts; not a new global
E3 interval. Reproducible diagnostic: compute all distances to seed,
a=(D==2).sum(1), b=(D==3).sum(1), hole=(D>1).all(1),
center=(D==0).any(1), covered=~(hole|center); assert 3*b+4*a<=84
on hole, 3*b+2*a<=66 on covered. For hole with a=7 build underlying
coordinate graph, assert degree two and detect cycle components.
