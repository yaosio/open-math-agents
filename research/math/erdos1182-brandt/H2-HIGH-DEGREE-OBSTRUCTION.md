# Linear high-degree exceptional sets in the sparse 3-colorable regime

This construction disproves a possible structural route, **not** the
Brandt conjecture: a maximal triangle-free 3-colorable host need not
either have two useful overlapping blue cliques or have its high
red degrees concentrated in a small exceptional set that can simply
be removed.

Use the sparse tripartite base \(J_0\) of H2-OBSTRUCTION.md with three
independent classes \(A,B,D\), each of size \(M\), and cross expansion:
no two subsets of distinct original classes of size at least
\(\varepsilon M\) each are anticomplete. Take
\(\varepsilon=1/200\) and \(M\) an arbitrarily large multiple of 16.
The mandatory cross matchings in that construction are retained.

Replace its special vertices \(s_A,s_B,s_D\) by three independent twin
groups \(S_A,S_B,S_D\), each of size \(t=M/8\). Join each \(S_i\)
completely to its corresponding original class \(i\). Add a single
vertex \(z\) adjacent to all three special groups, and no others.
No further edges have yet been added.

This is triangle-free and admits the proper three-coloring
\[
 A\cup S_B\cup S_D,\quad B\cup S_A,\quad D\cup\{z\}.
\]
Every same-color pair already has a red common neighbor: for pairs
inside an original class use any vertex of its special group; for
an original vertex and a special vertex of the same color use the
original vertex's mandatory neighbor in the corresponding other
original class; for pairs from \(S_B\cup S_D\), or within \(S_A\),
use \(z\); finally \(z\) and any vertex of \(D\) share a vertex of
\(S_D\). Add missing cross-color edges greedily whenever they preserve
triangle-freeness. As in H2-OBSTRUCTION.md, the result \(C\) is
maximal triangle-free and remains 3-colorable. Its properties below
hold for *any* such maximal extension.

The total order \(N\) is odd:
\[
 N=3M+3t+1=(27/8)M+1,\qquad n=(N+1)/2.
\]
The cross expansion among original classes persists. Consequently
the same arguments as H2-OBSTRUCTION.md give no homomorphism to
\(C_5\) and independence number at most
\[
 M+2\varepsilon M+3t+1<0.49N
\]
for large \(M\). In particular it satisfies the independence
assumption of R3.H2. Its maximum degree is at least \(M\), while
\(z\) has degree exactly \(3t\): no edge from \(z\) to an original
vertex can be added, due to the common special neighbor. Hence
\(\delta(C)\le3t<N/3\) and \(D(C)>n/3\). The extra bound for a
\(C_5\)-free host, \(7\delta(C)\le2N\), also holds. These are all the
qualitative host restrictions of R3.H2.

## No useful overlapping pair

Call an original class dominant for an independent set if its
intersection has size at least \(\varepsilon M\). Cross expansion
gives at most one dominant class per independent set.

For two independent sets with the same dominant class, their union
has size at most
\[
 M+4\varepsilon M+3t+1=1.395M+1<N/2
\]
for large \(M\). For two sets with different dominant classes (or
if one has none), their intersection has size at most
\[
 3\varepsilon M+3t+1=0.39M+1<0.126N.
\]
In fact it is less than \(N/8\) for large \(M\). Thus no pair of
blue cliques has both union size at least \(n\) and the overlap
needed by the pathwidth-based two-clique approach.

## A linear number of high-degree vertices must be removed

Every special vertex has red degree at least \(M\). Suppose fewer
than \(3t=3M/8\) vertices are removed from \(C\). At least one
special vertex remains, and it retains more than \(M-3t=5M/8\)
of its original neighbors. Therefore the red maximum degree of
the induced remainder exceeds
\[
 5M/8 > n/3=(9/16)M+1/3
\]
for large \(M\).

Consequently every deletion that reduces the red maximum degree
to at most \(n/3\), using the original guest order \(n\), must remove
at least \(3t=(N-1)/9\) vertices. This is a positive linear fraction
of the whole host, not merely a large constant number of exceptions.
The robust-deletion condition in SPARSE-FRONTIER.md, a remainder
with degree \(D'\le n/100\) and allowance \(6h\le D'\), cannot hold
for this family either.

## Consequence and limits

Even among maximal triangle-free 3-colorable graphs satisfying the
remaining high-degree H2 restrictions, it is false that failure of
the two-clique separator criterion forces high red degree to be
localized to an \(o(n)\) exceptional subset. The constructed host
has three substantial special groups and sparse-expandable original
classes. A successful embedding argument for all high-degree H2
must permit other structure, for example a more flexible multi-clique
embedding that tolerates many high-degree classes.

Nothing here proves that any guest fails to embed in these hosts.
The construction is an obstruction to two sufficient-condition
strategies, not to the conjecture itself.

In fact the analogous **pre-maximal** host does admit all such guests
despite the linear high-degree exceptional set. In choosing the
original random tripartite base of H2-OBSTRUCTION.md, also demand
maximum random degree at most \(M^{1/3}\). Each random degree has
mean at most \(2M^{1/4}\), so a Chernoff upper-tail bound and a union
bound over \(3M\) vertices show this additional condition holds with
probability \(1-o(1)\). The deletion of triangle edges only reduces
degrees; the mandatory matchings add degree two. Thus the original
triangle-free base \(J_0\) can be chosen with maximum degree \(o(M)\).

Delete all \(3t+1\) special vertices before maximal completion.
The remaining red host has order \(N'=3M\), independence at least
\(M\), and maximum degree \(o(M)\). For the original guest order
\(n=(27/16)M+1\), both endpoint values in the concave frontier
criterion of SPARSE-FRONTIER.md (with \(c=0\)) are positive for
sufficiently large \(M\), since the corresponding products
\((M+1)(N'-M)\) and \(n(N'-n+1)\) grow quadratically whereas the
degree-dependent losses are \(o(M^2)\). Thus this induced remainder
already contains a blue copy of every permitted guest.

This also handles any maximal completion whose induced graph on
the original classes happens to retain maximum degree \(o(M)\).
Arbitrary maximal completion can, however, increase these degrees;
the positive embedding conclusion has not been established for
every such completed host. The obstruction disproves small-exception
localization but does not rule out broader deletion theorems that
allow linear loss while retaining adequate host slack.
