# An approximate blue clique suffices (ordinary embedding theorem)

Fix q≥1 and 0<γ<1. There exists ε>0 depending only on q,γ such
that for all sufficiently large n the following holds. Let G be any
n-vertex graph with at most 2n+1 edges. Let C be a red graph on
N between 2n−1−εn and 2n−1 vertices, with max red degree at most
(1−γ)n. Suppose a subset I of the red host has |I|≥(1−ε)n, its
induced red maximum degree is at most εn, and it admits a partition
into at most q truly red-independent parts. Then G is contained in
the complement of C.

This is a high-degree host criterion, not a global red degree bound.
It requires a near-n-sized induced sparse subset, but the whole red
host may have degree almost n. Triangle-freeness is not needed in the
argument; for H2 it ensures maxDegree≤indepNum<(49/50)n, and the
3-colorability supplies q=3.

**Proof.** Fix a sufficiently large integer K≥64q/γ, and let H be the
guest vertices of degree>K, with L the other vertices. Then
|H|≤(4n+2)/(K+1)<γn/(8q) for large n, and |L|≥n/2.
Take b=ceil(K εn)+1, and give each part P of I effective capacity
cap(P)=max(0,|P|−b). Define E as their sum. If E≥n, assign all H to
a part of effective capacity at least n/q, place all remaining
vertices among the other slots arbitrarily, and use greedy placement
of those of degree≤K. Indeed high guests share one red-independent
part, and edges to previously placed guests in I forbid at most
K εn vertices inside a target part, less than its reserved slack b.

Now suppose E<n. Put t=n−E>0. Because |I|≥(1−ε)n and
E≥|I|−qb, we have t≤εn+qb. We can make this an arbitrarily small
fixed fraction of n by choosing ε small. Also |I|<n+qb, so at least
n−1−εn−qb≥n/2 host vertices are outside I. Every such v has at least
|I|−(1−γ)n≥(γ−ε)n≥γn/2 blue neighbors in I. Pigeonhole yields
a single part P of I and a subset B of outside vertices with
|B|≥n/(2q), such that every v∈B has at least βn blue neighbors in P,
where β=γ/(2q). In particular |P|≥βn.

Choose a uniformly random injection of H into P. For any guest x∈L,
at most K distinct neighbors of x are in H. For each v∈B, the
probability all those neighbors map to blue neighbors of v is at least
p=(β/4)^K for all sufficiently large n: the first K distinct samples
from P have at least βn−K blue choices at each stage and |P|≤2n.
This estimate also holds if x has fewer than K high neighbors.
Let B_x be the candidates v∈B that are blue to all mapped high
neighbors of x. Then E[|B_x|]≥p|B|. Since |B_x|≤|B|, the probability
that |B_x|≥p|B|/2 is at least p/2. Consequently some fixed placement
of H has at least p|L|/2≥pn/4 good low guests satisfying that bound.

From these good guests choose Y of size t pairwise distance at least
3 in the induced guest graph G[L]. Its max degree is at most K, so
each choice eliminates at most 1+K² choices from the good set. This
is possible for ε sufficiently small so t(1+K²)≤pn/4. These Y are
independent and their low-guest neighbor sets are pairwise disjoint.
Map the guests of Y into distinct candidates from B greedily, possible
because each |B_x|≥pn/(4q) and t can be smaller than this number.
Every guest edge from Y to H is now blue.

Place all guest neighbors of Y lying in L into P. Their total number
is at most Kt, none is in Y, and each has exactly one neighbor in Y.
For each choose a fresh position blue to that Y-neighbor's assigned
image. Each Y image has at least βn such positions in P, whereas the
number of all placements already made in P is at most |H|+Kt<βn/2
for ε sufficiently small. Thus there is room, and the total number
of occupied P slots is below cap(P) because |P|≥βn and b is small.
All edges among the preplaced guests inside P are blue, since P is
a truly independent red part.

Every remaining unplaced guest has degree at most K and no neighbor
in Y: all high guests and all low neighbors of Y are already placed.
There are exactly E guests not in Y. Assign remaining guests to free
effective capacities in the parts of I, preserving the preplacements
in P. Greedily embed them among those parts. They each have at most K
already placed neighbors within I, forbidding in total at most K εn
positions of their target part using the red max degree inside I.
Previously occupied positions there are at most cap(P')−1 for the
target part P', so b reserved slots suffice to find a fresh compatible
vertex. This embeds every guest edge in blue.

All parameter requirements on ε are finitely many strict inequalities
depending only on γ,q,K,p, with p>0. For instance choose ε so
(1+K²)(1+2q(K+1))ε < p/16,
(1+2q(K+1))ε < p/(16q), and
(K+1)(1+2q(K+1))ε < β/16, plus ε<γ/8.
Rounding is harmless for all sufficiently large n. This establishes the
uniform ordinary result; its constants are not intended to be useful
at small n.

## Relation to current target

For H2 (three-colorable, triangle-free, independent number below
0.98n), if there is a red subset I of at least (1−ε)n vertices
with maximum induced red degree≤εn, then this theorem embeds all
permitted guests. In particular a near-half almost-independent
subset is enough, even if an exact near-half independent set does
not exist. In H2, the matching-block theorem is a special method to produce
such a subset: choose larger parts from paired blocks and all unpaired
parts. A different high-degree host mechanism is needed when every
near-half subset retains substantial red max degree. The criterion
does not solve universal H2 by itself.
