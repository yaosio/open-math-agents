# A proof that overlapping-clique embeddings cannot cover all of R3.H2

This is an infinite-family obstruction to a proposed **proof method**, not
a counterexample to Brandt's conjecture. The proof below is ordinary
mathematics. It uses a sparse random tripartite base and then extends it
to a maximal triangle-free, 3-colorable graph. It works even with the exact
qualitative hypotheses of R3.H2 (after identifying the host order as \(2n-1\)).

## Theorem

For every fixed \(\eta>0\), there are arbitrarily large odd-order graphs
\(C\) which are maximal triangle-free, 3-colorable, have no homomorphism
to \(C_5\), satisfy \(\alpha(C)<0.49|C|\), \(\Delta(C)>0.01|C|\), and
\(\delta(C)=3\) or at least \(\delta(C)\le3\), and for which **no two
independent sets have both union of size at least \(|C|/2\) and
intersection of size at least \(\eta|C|\)**.

Thus the two-clique separator approach works for all weighted Andrásfai
hosts above the one-third minimum-degree threshold but cannot, as stated,
solve all sparser 3-colorable hosts.

## 1. Sparse expandable tripartite base

Choose a constant \(0<\varepsilon<\min(1/100,\eta/4)\) and an arbitrarily
large odd integer \(M\). Let \(A,B,D\) be three disjoint independent
classes of \(M\) vertices each, indexed modulo \(M\).

Insert three mandatory perfect matchings:
\[
 A_iB_i,\quad B_iD_i,\quad D_iA_{i+1}.
\]
Their union is a \(3M\)-cycle (for \(M>1\)), so it is triangle-free.
In particular every vertex has a mandatory neighbor in each other class.

Independently insert each remaining cross-class edge with probability
\(p=M^{-3/4}\). Call the resulting graph \(J\). The expected number of
triangles is at most
\[
 M^3p^3+3M^2p^2+3Mp=O(M^{3/4}).
\]
The terms count triples with zero, one, or two mandatory edges (three
mandatory edges cannot form a triangle). In the second term there are
at most \(3M\) mandatory edges and \(M\) possible third vertices; in the
third there are only \(3M\) mandatory length-two paths.
By Markov's inequality the number of triangles is at most \(M\)
with probability \(1-o(1)\).

Independently, with probability \(1-o(1)\), any two subsets \(X,Y\)
in different classes with \(|X|,|Y|\ge\varepsilon M\) have more than
\(3M\) random edges between them. Indeed at least
\(\varepsilon^2M^2-M\) independently randomized pairs lie between
them, so their expected random-edge count is at least
\(\tfrac12\varepsilon^2M^{5/4}\) for large \(M\). A multiplicative
Chernoff bound gives probability \(\exp[-\Omega_\varepsilon(M^{5/4})]\)
of falling below half this expectation, which exceeds \(3M\) for
large \(M\). Union bound over at most \(3\cdot 2^{2M}\) choices.

Fix an outcome satisfying both properties. Delete every random edge
lying in a triangle of \(J\). This deletes at most \(3M\) edges and
preserves all mandatory edges. The resulting graph \(J_0\) is
triangle-free, and retains the **cross expansion property**:

> No two subsets of distinct original classes, each of size at least
> \(\varepsilon M\), are anticomplete.

This uses no unproved random graph model; the probability calculation
is an existence proof. Only the elementary Chernoff and Markov bounds
are used.

## 2. Make the graph maximal triangle-free without losing 3-colorability

Add four vertices \(s_A,s_B,s_D,z\). Join \(s_A\) to every vertex of
\(A\), \(s_B\) to every vertex of \(B\), and \(s_D\) to every vertex of
\(D\). Join \(z\) to all three \(s\)-vertices and to no original vertices.
Add no other incident edges yet.

The new graph is triangle-free: each \(s\)-vertex has an independent
original neighborhood and the three \(s\)-vertices are mutually
nonadjacent. It has the following 3-coloring:
\[
 A\cup\{s_B,s_D\}, \qquad B\cup\{s_A\}, \qquad
 D\cup\{z\}.
\]
Crucially every pair of distinct vertices of the same color already
has a common neighbor:

- Within an original class, use its corresponding \(s\)-vertex.
- A vertex of \(A\) and \(s_B\) or \(s_D\) use that original vertex's
  mandatory neighbor in \(B\) or \(D\), respectively.
- \(s_B,s_D\) have common neighbor \(z\).
- A vertex of \(B\) and \(s_A\) use the mandatory neighbor in \(A\).
- A vertex of \(D\) and \(z\) share \(s_D\).

Add any missing cross-color edge that preserves triangle-freeness,
until no such edge remains. This finite process gives a maximal
triangle-free graph \(C\): every omitted cross-color edge would create
a triangle, and every same-color pair has its original common-neighbor
witness, which cannot be lost by adding edges. The original coloring
is still proper.

The order is \(N=3M+4\), which is odd for odd \(M\). Vertex \(z\) has
degree exactly three: every original vertex has a common neighbor with
\(z\), so no new incident edge can be added. Also \(d(s_A)\ge M\),
hence \(\Delta(C)>N/100\). The cross expansion property of the base
persists after the extension.

## 3. Independence and forbidden homomorphism

Any independent set \(I\) has at most one dominant original class
where its intersection has size at least \(\varepsilon M\).
Otherwise two such intersections would be anticomplete in violation
of cross expansion. Thus
\[
 |I|\le M+2\varepsilon M+4<0.49N
\]
for all sufficiently large \(M\), proving the required independence
bound.

Suppose \(C\to C_5\) were a graph homomorphism. In each of the three
original classes choose a fiber of size at least \(M/5\) (pigeonhole).
These subsets have size at least \(\varepsilon M\). Cross expansion
implies every pair of them has a red edge. Their three images must
therefore be distinct and pairwise adjacent in \(C_5\), impossible
because \(C_5\) is triangle-free.

Taking \(n=(N+1)/2\), the inequalities above give
\(n<50\Delta(C)\), \(50\alpha(C)<49n\), and \(3\delta(C)\le N\).
If \(C\) has no \(C_5\), the additional R3.H2 bound
\(7\delta(C)\le2N\) is certainly satisfied for large \(N\).
All host assumptions of R3.H2 are satisfied.

## 4. No useful pair of independent sets

Let \(I,J\) be two independent sets. If they have the same dominant
original class, then their union contains at most \(M+4\varepsilon M\)
original vertices and at most four special vertices; for large \(M\),
\[
 |I\cup J|<N/2.
\]
If their dominant classes are different, each of the three class
intersections \(I\cap J\) has size less than \(\varepsilon M\),
hence \(|I\cap J|<3\varepsilon M+4<\eta N\) for large \(M\).
If either has no dominant class, the latter bound holds directly.

This proves the theorem. In particular there is no universal
positive constant overlap guarantee for pairs of independent sets of
combined size at least half the host in R3.H2. A proof of the full
embedding conjecture must use other blue structure for these hosts
(or a more complicated embedding mechanism). This does not rule out
embedding the guest: those hosts may in fact be easy by other means.

## Interpretation

The small random maximal-host diagnostics in host-pair-probe.log all
met the two-clique criterion, but this infinite construction shows
why extrapolating that success would be wrong. It also leaves the
weighted Andrásfai proof intact: our hosts are deliberately in the
low-minimum-degree R3.H2 class. No novelty or full-conjecture claim.
