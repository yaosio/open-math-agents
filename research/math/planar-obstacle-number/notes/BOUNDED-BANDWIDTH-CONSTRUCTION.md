# Uniform obstacle number for bounded-bandwidth graphs

**Ordinary theorem (independently audited).** Every graph of bandwidth at most b has obstacle number at most

    (2b+1) + 3 binom(2b+1,2).

The order of the graph does not enter the bound. More generally, suppose vertices have labels in [m] and positive integer indices, at most one vertex of each label-index pair, no same-label edges, and for each two labels a,b the edges are a subset of the pairs whose indices differ by one prescribed integer d_ab. Then the uniform bound is m+3 binom(m,2).

This extends the bounded-component construction in BOUNDED-COMPONENT-CONSTRUCTION.md to nonzero offsets. The construction allows arbitrary edge deletions and absent vertices.

## Fixed-offset pair lemma

Use the same generic circle bases and tangent clusters, with t_i=i epsilon. Pair coordinates are A_i=(c+s t_i,-s+c t_i), B_j=(c-s t_j,s+c t_j), c,s>0. Write u=(t_i+t_j)/2 and h=(t_i-t_j)/2. Their line is exactly

    x = c+s h + s u/(s-c h) * (c u-y).

For each possible pair, |h|,|u|<=T=N epsilon. Throughout the midpoint strip 0<=y<=2cT, all such lines lie within O(T²) of c+s h; the constant is uniform over i,j for small epsilon, since s-c h>=s/2. Distinct values of the integer i-j give centers separated by at least s epsilon/2. Take epsilon so small that the error is <s epsilon/16, possible since T²/epsilon=N² epsilon tends to zero with N fixed.

For the chosen offset h0, all matching-segment intersections at y=0 are within s epsilon/16 of x0=c+s h0, and all other intersections are outside (x0-s epsilon/4,x0+s epsilon/4). Two transverse line segments on y=0 cover all unwanted-offset intersections to the left and right of the central gap, respectively. Each misses the chosen-offset segments. For a pair with no allowed edges, one full transverse blocker suffices.

At y_i=2c u_i, the selected-offset line indexed i is uniquely leftmost within its family: the difference to any other chosen-offset line j is

    s c/(s-c h0) * (u_j-u_i)^2 > 0.

The point is on the actual segment for small epsilon. A vertical spine near x=x0-s epsilon/8 lies strictly to the left of every chosen-offset line over the entire relevant strip. Its horizontal teeth can select exactly the missing pairs of this offset, stopping at their left-envelope contact points. All y_i>0 are distinct, and the comb fits inside the central channel; even the other-offset lines miss it. Thin closed regular neighborhoods of these three polygonal trees give disjoint polygonal obstacles. All intersections to be blocked are interior after thickening, all retained segments have strictly positive clearance.

As before, vertex-label clusters have one outer comb each, and every pair's midpoint neighborhood is disjoint from every other base-pair corridor. General position follows by small perturbation.

## Bandwidth

A bandwidth-b ordering v_0,...,v_(n-1) has every edge joining positions differing by at most b. Assign label i mod (2b+1) and index 1+floor(i/(2b+1)). Same-label vertices cannot be adjacent. For distinct labels a,b, any possible edge has signed difference congruent to b-a modulo 2b+1, and lies in [-b,b]. There is exactly one such integer, so exactly one possible index difference. The pair lemma proves the claimed bound. (The letter b for a label is distinct from the bandwidth parameter in this arithmetic.)

Consequently for each fixed w the class of graphs that are subgraphs of the strong product P_N boxtimes K_w, including arbitrarily long strips with arbitrary missing edges, has bounded obstacle number: list consecutive bags in order, giving bandwidth <=2w-1. Alternatively color each layer by index modulo 3 and local slot, obtaining m=3w and one prescribed index difference for each label pair.

This is genuinely independent of the number of vertices, but arbitrary planar graphs have unbounded bandwidth and unbounded strip width. It is not a resolution of the planar conjecture.

## Stronger bound and arbitrary fixed-dimensional grid products

The independent audit also yields an extension with r allowed index differences for each label pair, not necessarily the same choices for different pairs or graphs. Distinct channels stay disjoint as above; r+1 transverse intervals cover every forbidden channel and avoid all r allowed ones. Then use up to r selector combs, each within its own allowed channel. Thus the bound is m+(2r+1) binom(m,2). In particular take m=b+1 labels modulo b+1 for bandwidth b. For labels a<b', the signed position difference must be congruent to b'-a and at most b in absolute value, so there are at most two allowed row-index differences, 0 and -1. Hence the improved bound

    obs(G) <= (b+1)+5 binom(b+1,2).

For b=0, the one vertex-cluster comb gives the bound 1.

The same proof works when each vertex index is an integer vector in a fixed-dimensional box, and the allowed differences are in a fixed finite set D of displacement vectors. Encode the box in a mixed-radix integer (injectively); the encoded difference of a pair is a linear function of its displacement. It may coincide for different offsets, but choosing radices greater than twice the coordinate ranges makes this map injective on the entire difference box. Thus the original pair theorem applies with at most |D| channels, no dependence on the box sizes. Color vertices by coordinates modulo an integer larger than twice the maximum absolute displacement coordinate; no eligible edge has equal labels. This gives a uniform bound on obstacle number for all subgraphs of fixed-dimensional grids with any fixed finite neighborhood, including strong products of arbitrarily long paths and all arbitrary edge deletions. For example the king's graph on a rectangular grid, and any graph obtained by deleting edges and vertices, have a uniform bound even as both grid dimensions grow.

These claims are ordinary geometric proofs, independently audited for the fixed-offset/multiple-offset construction; no Lean formalization or general planar bound is claimed. Search for prior bounded-bandwidth/component results found the general counting/FPT paper https://arxiv.org/abs/2206.15414 and Morin's obstacle problems https://patmorin.github.io/obstacle-numbers.html, but did not establish novelty. No priority claim is made.
