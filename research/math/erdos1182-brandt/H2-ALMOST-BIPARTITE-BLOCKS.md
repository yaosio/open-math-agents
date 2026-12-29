# Embedding into nearly disjoint bipartite red blocks

An ordinary sufficient condition for the high-degree three-colorable host
regime, independent of the red maximum degree. This result targets a
different structural property than the two-clique or low-degree deletion
criteria.

## Block embedding theorem

Fix a number of groups q≥2 and a real gap 0<γ<1. There is a fixed
ε>0, depending only on q,γ, such that for all sufficiently large n the
following holds. Let G be any n-vertex graph with e(G)≤2n+1 (connectedness
is not needed here). Let red C have at least 2n−1−ε n vertices and at
most 2n−1 vertices, partitioned into at most q sets each independent
in C, of size at most (1−γ)n. Suppose there is a matching of these
parts (some parts may be unmatched), and each host vertex has at most
ε n red neighbors outside its one matched partner part. Then G embeds
in the complement of C. Red edges between matched parts can be arbitrary
and may have linear degrees. This theorem does not require that C is
triangle-free.

**Proof.** Set integer K≥32q/γ and b=ceil(K ε n)+1. Effective capacity
of a part P is cap(P)=max(0,|P|−b). Call a guest vertex high if
its degree exceeds K. There are at most (4n+2)/(K+1) high vertices,
hence fewer than γ n/(4q) for large n. Choose the larger part from
each matched pair and all unmatched parts. Let S (resp. E) be the
sum of their sizes (resp. effective capacities). Then
$$
 S\ge (2n-1-\varepsilon n)/2,\qquad
 E\ge S-qb.
$$
If E≥n, assign high vertices to one chosen part of effective capacity
at least n/q. Distribute other guest vertices arbitrarily into chosen
parts within their effective capacities.

If E<n, set t=n−E. We have t≤(εn+1)/2+qb. For ε sufficiently small
in terms of K,q,γ and n large, t and b are arbitrarily small fixed
fractions of n. Since S≤E+qb<n+qb, the unchosen parts have total
size ≥ n−1−εn−qb≥n/2. Choose an unchosen part B of size ≥n/(2q),
matched to chosen A of at least that size. Then cap(B)≥t.
The sum of effective capacities of chosen parts other than A
is ≥n−(εn+1)/2−qb−(1−γ)n≥γn/2, so some other chosen C₀
has effective capacity ≥γn/(2q). All high vertices fit in C₀.

Select t non-high guest vertices Y for B. Their union with their
guest neighbors has size ≤(K+1)t. Choose X of size cap(A) among
guest vertices that are neither high, in Y, nor adjacent to Y.
This is possible since cap(A)≤(1−γ)n, and for suitably small ε,
(K+1)t+(4n+2)/(K+1)<γn. In particular no guest edge joins X,Y.
Assign X to A, Y to B, all high vertices to C₀ and the remaining
guests arbitrarily among the remaining chosen capacities. The latter
sum is exactly the number of remaining guests, because t=n−E.
This assignment respects all capacities, and the only matched pair
having guest vertices in both parts is A,B, with no guest edge
between them.

In either case, first map all high guest vertices injectively into
their assigned single independent red part. Their mutual guest edges
are blue automatically. Then map non-high guest vertices one at a
time to their assigned parts. Each vertex has at most K prior
neighbors, each forbidding at most εn positions in its assigned
part: if those two parts are matched partners there is no such
guest edge, and otherwise the hypothesis bounds red neighbors.
Previously occupied positions in the target part are at most
cap(P)−1≤|P|−b−1. Since b>K ε n, a new compatible position exists.
All guest edges become blue. This proves the theorem.

For an explicit admissible choice of ε, it suffices to take
ε=γ/(100 q (K+1)^2); all stated strict inequalities then follow
as n grows. The proof handles the entire class satisfying the
partition condition, not a finite list of host orders.

## Consequence for uniformly cross-expanding 3-color classes

Assume a triangle-free red host of order 2n−1 has a proper
three-color partition V₁,V₂,V₃. Suppose any two subsets from distinct
classes each of size at least ηn have a red edge. Here η>0 is a
small fixed constant to be specified, and assume no independent
host set has size ≥(1−γ)n. (For H2 one can take γ=1/50.)

Every vertex v can have ≥ηn red neighbors in at most one of the
other two classes. Otherwise the two large neighbor sets are
anticomplete by triangle-freeness, contradicting expansion.
Partition each class into at most three types: vertices pointing
to one of the other classes if that class has ≥ηn red neighbors,
and an unpointed type otherwise. All ≤9 types are independent.
Declare matched pairs between types pointing reciprocally to each
other. A red edge not between matched types has at least one end
at which it is to a class other than the chosen direction (if no
direction is chosen, either other class). Therefore the total
number of weak red edges is at most 2ηn(2n−1). Delete all vertices
having weak red degree >sqrt(η)n. By the degree sum, fewer than
8sqrt(η)n vertices are deleted. In the induced remainder every
weak red degree is ≤sqrt(η)n. Every type is still independent
and smaller than (1−γ)n. Apply the block theorem with q=9 and
ε≥8sqrt(η), choosing η sufficiently small depending only on γ.

This proves the entire uniform cross-expansion subfamily of H2
with no restriction on original red maximum degree. Note that
failure of the earlier two-overlapping-clique criterion need not
imply this cross-expansion property; arbitrary H2 hosts may have
large anticomplete cross pairs. Thus the original conjecture remains
open. In particular the linear special-group construction in
H2-HIGH-DEGREE-OBSTRUCTION.md need not meet this expansion
hypothesis for its actual proper coloring.
