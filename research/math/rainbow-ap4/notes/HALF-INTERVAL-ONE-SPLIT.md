# Half-interval merge: a uniform positive density and one-split criterion

**Theorem (ordinary proof).** Suppose p>=10000 is prime, A,B,C,D are a balanced partition of Z_p, and V=C∪D is an interval in some nonzero affine direction. Then at least 10^-6 of all oriented four-term progressions (including zero difference in the denominator) contain one A, one B, and two V points. Consequently if ||1_C−1_D||_{U³}<1/(12·10^6), then there is a rainbow four-term progression. Unlike the two-split criterion this requires no uniformity of A−B. The merged interval requirement is still restrictive.

## Proof: a thick anti-diagonal graph of U=Z_p\V

Use a common affine transformation to set U=[0,n−1], V=[n,p−1], where n=|A|+|B| and |2n−p|<=3. Let K=floor(n/10), L=floor((n−2K)/40), and b=floor((n−40L)/2). Partition the core [b,b+40L−1] into 40 blocks I_i=[b+iL,b+(i+1)L−1], 0<=i<40. Both ends of the core are at least K from the corresponding ends of U. Its omitted part has size at most 2K+39. Subdivide each block into the three classes mod 3, giving 120 types, each containing at least floor(L/3)>=p/400 (for p>=10000, since n>=(p−3)/2 and L≥0.02n−1).

Join types (i,r) and (j,s) whenever |i+j−39|<=1 and s=r−p (mod 3), treating these as undirected edges. Every x,y in two such types satisfy |x+y−(n−1)|<=2L+1. They are distinct since p is not divisible by 3. Put δ=x+y−(n−1). Then d=(y−x+p)/3 is a positive integer <p, and the AP x,x+d,x+2d,x+3d ends at y modulo p. The middle two points satisfy

    3(x+d) = x+n−1+δ+p,
    3(x+2d) = y+n−1+δ+2p.

They are both in V: since x,y are at least K away from the ends of U and |δ|<=2L+1, the first expression is ≥3n and the second ≤3p−3. Explicitly, K−(2L+1)≥5 for p>=10000, so x+δ≥5≥2n−p+1 and y+δ≤n−6≤p−n−2. The first intermediate point precedes the second, so both bounds suffice. Thus every type edge is a complete bipartite graph of actual U-pairs lying in an AP with two V points.

The finite type graph is connected: two exact reflections send (i,r) to (i,r−2p), generating all residues mod 3. A reflection followed by a reflection shifted one bin connects i to i+1 for i<39. Thus all 120 types belong to a connected graph.

Each of A,B contributes at least p/8 core vertices: each class has size ≥(p−3)/4 and the omitted part is at most 2K+39≤(p+3)/10+39. Assign each type its majority color (break ties arbitrarily).
* If both majorities occur, connectedness gives an edge between different-majority types. It contributes at least (p/800)^2 A–B pairs.
* If all majorities are A, some type contains at least p/(8·120)=p/960 vertices of B. Any neighboring type contains at least p/800 A vertices, so there are ≥p²/768000 crossing pairs. Same argument with A/B exchanged.

In either case >p²/10^6 distinct pairs of U vertices, one each of A,B, belong to APs with two V points. The APs are distinct because the U pair is determined by an AP with exactly two U points. Therefore the normalized probability P(A,B,V,V) is at least 10^-6.

## Quantitative criterion

For each of 12 ordered locations i,j for A,B, with remaining positions k,l assigned V, write v=1_V, g=1_C−1_D. The indicator for one C and one D on k,l is (v_k v_l−g_k g_l)/2. Sum, then apply the usual generalized von Neumann U³ bound for each of the 12 correction terms:

    P(rainbow AP4) >= 1/2·(10^-6 − 12||g||_{U³}).

This is a uniform sufficient condition, not a proof every balanced four-coloring satisfies a split-uniformity hypothesis. The general question of positive density for A,B,V,V over arbitrary merged V remains open.

## Failed shortcut / isolated vertices

A graph with edges from U-pairs completing to two V-points cannot have universal strictly positive minimum degree. For p≡1 mod24, choosing V as the nonzero quadratic residues gives |V|=(p−1)/2 and 0∈U isolated: every AP containing 0 has its other terms among d,−d,2d,−2d,3d,−3d for some d. Because −1,2,3 are squares, these are all of the same quadratic character, never exactly two V. This does not contradict an oversized component.

A finite pair-marginal LP using all AP4s in one-dimensional arithmetic windows up to length 14 fails to rule out the abstract local pattern A,B,V,V being absent (see source/three_color_local_lp.py). The LP only tests a relaxation; feasibility is not a counterexample on a prime cycle.
