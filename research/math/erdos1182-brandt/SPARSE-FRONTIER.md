# Degree, independence, and common-neighbor packing frontier

This is an ordinary, uniform sufficient condition for sparse-guest
embedding. It applies to some of the remaining R3.H2/H3 hosts, not to all
of them. There is no claim of a solution of the original Brandt conjecture.

## The theorem

Let \(G\) be a connected graph on \(n>0\) vertices with at most \(2n+1\)
edges. Let \(C\) be a triangle-free red graph on \(N\ge n\) vertices,
with maximum degree \(D\) and independence number \(\alpha\).
Suppose every distinct nonadjacent pair of vertices of \(C\) has at
least \(c\) common red neighbors, for some integer \(0\le c\le D\).
This condition permits \(c=0\) for arbitrary triangle-free graphs,
and \(c=1\) for maximal triangle-free graphs.

If \(\alpha\ge n\), the embedding into the blue complement of \(C\) is
immediate. Otherwise define the concave quadratic
\[
 F(s)=s(N-s+1)-D(2n+2s+2)+2c(n+1).
\]
If
\[
 F(\alpha+1)>0,\qquad F(n)>0,
\]
then \(G\) embeds into the complement of \(C\).

The codegree parameter \(c\) can be taken as zero even for hosts that are
not triangle-free, because the ordinary union bound used in the proof
then holds without that assumption. The gain for positive \(c\) uses the
triangle-free property.

## Proof of the red-neighborhood union estimate

Let \(A\) be a set of \(d\) host vertices. The induced blue graph on \(A\)
has at most two connected components if \(A\ne\varnothing\): three
components would give a red triangle by choosing one vertex from each.
Choose a spanning tree in each blue component, and order its vertices
with a root first and each other vertex after its parent.

Each root's red neighborhood adds at most \(D\) new vertices to the
union of red neighborhoods, and each later vertex shares at least \(c\)
red neighbors with its already included blue parent. It adds at most
\(D-c\). Thus for every \(d\), including \(d=0,1\),
\[
 \left|\bigcup_{v\in A} N_C(v)\right|
 \le dD-\max(0,d-2)c
 \le d(D-c)+2c.                         \tag{1}
\]
Without the common-neighbor improvement, the same proof is just the
usual union bound \(dD\).

## Proof of the embedding criterion

Suppose \(G\) does not embed. Choose a vertex-minimal nonembeddable
induced subgraph \(H\) of \(G\), and write \(s=|H|\).
The independent set of size \(\alpha\) in the red host is a blue clique,
so \(s>\alpha\). Also \(s\le n\).

Let \(v\in H\) have minimum degree \(d\). By minimality, \(H-v\) embeds
in the blue host. To extend this embedding, at most \(s-1\) host vertices
are already used, and the images of the \(d\) neighbors of \(v\) forbid
the red-neighborhood union in (1). If the union of used and forbidden
vertices had size \(<N\), the embedding could be extended. Therefore
\[
 N\le s-1+d(D-c)+2c.                    \tag{2}
\]

Because \(G\) is connected and \(H\) is nonempty, there are at least
\(n-s\) distinct edges of \(G\) that are not edges of \(H\).
One direct proof is to root a multi-source breadth-first search forest
at all vertices of \(H\), and for each vertex outside \(H\) choose
one incident edge toward its predecessor. Each chosen edge is distinct
(distance to \(H\) decreases along it), and no such edge lies inside \(H\).
Hence
\[
 e(H)\le e(G)-(n-s)\le n+s+1,
 \quad sd\le 2e(H)\le2n+2s+2.
\]
Multiplying (2) by \(s\) and using \(D-c\ge0\) gives
\[
 s(N-s+1-2c)\le (D-c)(2n+2s+2).
\]
Rearranging yields exactly \(F(s)\le0\).

But \(F\) is concave (its leading coefficient is \(-1\)). Its value
at any point of the real interval \([\alpha+1,n]\) is at least the
minimum of its two endpoint values, both strictly positive by hypothesis.
Contradiction.

For \(c=0\), this proof can equivalently be phrased using the existing
connected edge-contraction method of BrandtSparse: induct on guest order
\(s\) with edge count \(\le n+s+1\). The strict frontier inequality implies
that the minimum-degree vertex can always be unfolded after contracting
an edge, by the ordinary union bound. The induced-minimal proof above
directly works also with the strengthened common-neighbor estimate.

## Meaning of the frontier

For \(N=2n-1\), the exact endpoint conditions are
\[
 (\alpha+1)(2n-\alpha-1)
   > D(2n+2\alpha+4)-2c(n+1),
\]
\[
 n^2 > D(4n+2)-2c(n+1).
\]
These formulas are uniform in \(n\), not checks of finitely many guest
orders. They can be read asymptotically by setting
\(\alpha=A n,\ D=\Delta n,\ c=\gamma n\); it is sufficient that
\[
 A(2-A)-2\Delta(1+A)+2\gamma>0,\qquad
 1-4\Delta+2\gamma>0.
\]
Strict real inequalities absorb integer rounding for sufficiently large
\(n\). In particular:

- With \(c=0\) and \(D=0.1n\), independence number \(0.12n\) is sufficient
  (asymptotic first-endpoint margin \(0.0016n^2\)); this is well outside
  the \(D\le n/50\) regime already discharged by the prior reduction.
- If \(\alpha=D=0.1n\), even though the basic independence bound is
  tight, \(c>0.015n\) asymptotically suffices. The common-neighbor
  condition is natural for weighted dense quotient blow-ups.
- In a maximal triangle-free graph, \(c\ge1\) always, but that alone
  is not a linear improvement when \(D=\Theta(n)\). Hosts with very
  low codegree or large red degree can still fail both endpoint checks.

In particular, with \(N=2n-1,c=0\), **if \(2(\alpha+1)\ge n\) and
\(4D\le n-1\)**, the criterion automatically holds. Indeed for
\(\alpha+1\le s\le n\),
\[
 \begin{aligned}
 4F(s)&\ge4s(2n-s)-(n-1)(2n+2s+2)\\
      &=2\big[(n-s)(2s-n)+s+1\big]>0.
 \end{aligned}
\]
In H2, 3-colorability gives \(\alpha\ge\lceil(2n-1)/3\rceil\), so
this discharges all such hosts with max degree at most
\(\lfloor(n-1)/4\rfloor\), well beyond the \(n/50\) prior cutoff.
The same argument applies to H3 when its independence number meets
the displayed condition.

## A stronger H2 range by unfolding both endpoints

There is a further universal gain for triangle-free red hosts with
a large independent set. Let \(N=2n-1\) and assume
\[
 \alpha\ge\left\lceil\frac{2n-1}{3}\right\rceil,\quad
 4D\le 2n-2-\left\lfloor\frac{9(n+1)}{11}\right\rfloor,\quad
 3D\le n-2.                              \tag{3}
\]
Then every connected \(n\)-vertex guest with at most \(2n+1\) edges
embeds in the complement. In particular this holds for every
3-colorable triangle-free red host satisfying the two degree bounds.
Asymptotically, every \(D\le(13/44-\epsilon)n\), for fixed
\(\epsilon>0\), meets those bounds.

We use the same connected edge-contraction induction as the prior
BrandtSparse argument, with guest order \(s\le n\) and edge bound
\(e(J)\le n+s+1\). Contracting an edge preserves connectedness,
reduces the vertex count by one, and reduces the edge count by at
least one. If \(s\le\alpha\), map the guest into a blue clique.

After contracting an edge \(xy\) and embedding the contracted guest,
view the partial placement as mapping both \(x,y\) to the same
collision vertex \(z\), and all other vertices injectively. All edges
except the contracted edge already respect blue adjacency.
The standard one-end unfolding works if some endpoint has degree
\(d\) with \(s+dD\le N\): there are at most \(s-1\) occupied vertices
and at most \(dD\) additionally forbidden by red neighborhoods.

**Two-end unfolding lemma.** If both \(x,y\) have degree at most
\(r\) and \(s+(r-1)D+1\le N\), the edge can always be unfolded.
For either endpoint the set of fresh host positions compatible
with all external neighbors (excluding the other endpoint) has
size at least
\[
 N-(s-1)-(r-1)D\ge2.
\]
If either endpoint has such a position blue-adjacent to \(z\),
move just that endpoint there and keep the other at \(z\).
Otherwise both candidate sets lie in \(N_C(z)\): each candidate
is fresh, distinct from \(z\), and not blue-adjacent to \(z\).
This red neighborhood is independent, by triangle-freeness.
Choose distinct positions from the two candidate sets (each has
size at least two) and move **both** endpoints. Their mutual edge
is then blue, their edges to external neighbors are valid by
construction, and injection is restored.

Set \(t=\lfloor9(n+1)/11\rfloor\). For a connected guest \(J\) of
order \(s>\alpha\) and edge count \(\le n+s+1\), the induction
proceeds as follows.

**Case \(s\le t\).** If \(J\) has a vertex of degree at most four,
choose any incident edge of that vertex and contract it. It exists
since \(J\) is connected and \(s>1\). The first degree bound of
(3) gives \(s+4D\le N-1\), allowing single-end unfolding.
Otherwise all degrees are at least five. The edge bound gives
\(5s\le2e(J)\le2n+2s+2\), so \(3s\le2n+2\). On the other hand
\(s\ge\lceil(2n-1)/3\rceil+1\) gives \(3s\ge2n+2\).
Thus equality holds throughout, and \(J\) is exactly 5-regular.
Contract any edge and unfold both endpoints using \(r=5\);
the same bound \(s+4D+1\le N\) holds.

**Case \(s>t\).** If there is a vertex of degree at most three,
single-end unfolding follows from \(s+3D\le N-1\).
Otherwise minimum degree is at least four. There must be an edge
between two degree-four vertices. Indeed, if \(L\) is the set of
degree-four vertices and is independent, all its edges go to
\(H=V(J)\setminus L\), whose vertices have degree at least five.
Writing \(\ell=|L|\), \(h=|H|\), this gives
\[
 2e(J)\ge4\ell+\max(4\ell,5h)
       \ge\frac{40}{9}(\ell+h)=\frac{40}{9}s.
\]
For the second inequality, if \(4\ell\ge5h\), then
\(9\cdot8\ell\ge40(\ell+h)\); otherwise
\(9(4\ell+5h)\ge40(\ell+h)\).
But \(s>t\) implies \(11s>9(n+1)\), whence
\(2e(J)\le2n+2s+2<40s/9\), a contradiction. Contract the edge
between two degree-four vertices and unfold both endpoints with
\(r=4\), using \(s+3D+1\le N\).

All induction cases are covered. This establishes the stated
uniform H2 degree range. The constants arise from the exact
degree-budget threshold and the two-end unfolding, not a finite
search over guest graphs. It does not cover hosts with \(D\) above
this range or H3 hosts with insufficient independence.

The same proof also incorporates the common-neighbor gain (1):
in the two bounds (3), replace \(4D\) by
\(4(D-c)+2c=4D-2c\), and \(3D\) by
\(3(D-c)+2c=3D-c\). Both single-end and two-end forbidden-position
counts use (1) on the relevant set of external neighbor images.
Hence, with fixed positive asymptotic margins, the larger degree
range
\[
 D<\frac{13}{44}n+\frac c2,\qquad D<\frac n3+\frac c3
\]
also suffices under the same independence-number condition.

The local two-end unfolding with supplied fresh positions, and the
degree-count arithmetic, are kernel-checked in
lean/TwoEndUnfold.lean (only standard Lean axioms).

The criterion does not prove that all hosts in H2 or H3 satisfy these
inequalities. In particular one must not infer positive linear codegree
merely from maximality or 3-colorability. The H2 expansion construction
in H2-OBSTRUCTION.md defeats a universal two-overlapping-clique approach;
this frontier may handle some other sparse hosts without requiring
two overlapping blue cliques.

## Separate robust-deletion lemma

The existing BrandtSparse proof also generalizes to a host with
\(N=2n-1-h\) vertices if \(100D\le n\) and \(6h\le D\).
The new standalone arithmetic lemma RobustSparseScale.lean is
kernel-checked under the standard axioms. It keeps all three list and
movement inequalities of the original scale lemma, using
\[
 d\ge100,\qquad
 (s-D)d+E\le3s+h+2,\qquad
 97s\le100D+h+2.
\]
Here \(s\) is the order of the contracted connected guest, \(d\) its
minimum degree, and \(E\) the sum of degree excesses above \(d\).
This permits deleting a small exceptional set before applying the sparse
embedding argument, **provided the actual induced remainder** has the
required maximum degree. Arbitrary maximal triangle-free completions of a
sparse red graph need not preserve a small maximum degree, so this does
not automatically handle the maximal H2 obstruction family.
