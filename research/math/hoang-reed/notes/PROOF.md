# Hoàng–Reed: a triangle corridor proof
Target: opg-hoand-reed-conjecture.R3.H2.R1.H1.R1.H1 (the k=2 leaf).
This is a formalization target; the Hoàng–Reed k=2 theorem is already known.
The argument does not use the order bound or orientation hypothesis.

Fix a triangle a→b→c→a. Define a path relation R in which every edge must
have a destination outside the triangle; zero-length paths are allowed.
The union of the sets reached from a,b,c by R is closed under all outgoing
edges and nonempty. By the minimality assumption (any proper nonempty induced
subgraph has some vertex with internal outdegree below two), it contains every vertex.

For R(z,x), the corridor P(z,x) consists of vertices v with R(z,v) and R(v,x).
Every vertex other than x has a successor in P. If x→t and either t=z or
t→z, then P∪{t} has internal minimum outdegree one. Any R path ending in
the triangle has zero length; thus the only triangle vertex in P is z
when z belongs to the triangle.

The stipulated overlap inequality forces any two nonempty internally
minimum-outdegree-one sets to have at least two common vertices.
Consequently if x→z and z is in the triangle, R(z,x) is impossible:
the corridor closed by x→z would otherwise meet the triangle only at z.

Choose x with arcs to a,b and y with arcs to b,c, from the rotated triangle
witness hypothesis. Since every vertex is reached and R(a,x),R(b,x) are
impossible, R(c,x) holds. Likewise R(a,y) holds.
Form S=P(c,x)∪{b}, closed via x→b→c, and T=P(a,y)∪{c}, closed via y→c→a.
Both have internal minimum outdegree one. If a common vertex is not c,
it lies in P(a,y). It cannot be b (no nontrivial R path ends in the
triangle). It thus lies in P(c,x), yielding R(a,v) and R(v,x), contrary
to the impossibility of R(a,x). Hence S∩T⊆{c}, a contradiction.

The assumptions themselves are inconsistent, so the required conclusion follows.
