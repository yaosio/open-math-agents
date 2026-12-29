# Brandt lower bound for the entire Andrásfai-host subfamily

This is an ordinary mathematical proof, **not yet a Lean formalization**, of
one unrestricted host subfamily in the dense hypothesis R3.H1. It is not a
solution of Erdős 1182 or of all R3.H1.

## Embedding from two overlapping cliques

**Lemma.** Let \(G\) have \(n\) vertices and pathwidth at most \(p\). Suppose
the desired host \(H\) contains two cliques \(L,R\) such that
\[
 |L\cup R|\ge n,\qquad |L\cap R|\ge p+1.
\]
Then \(G\) embeds in \(H\) (not necessarily as an induced subgraph).

Indeed write \(a=|L\setminus R|,\ b=|R\setminus L|,\ s=|L\cap R|\).
If either clique has at least \(n\) vertices, the result is immediate.
Otherwise take a nice path decomposition of width \(p\), starting and
ending with empty bags, introducing or forgetting one vertex per step.
Choose a cut immediately after exactly \(a\) vertices have been forgotten.
The forgotten set \(A\) has size \(a\), the current bag \(S_0\) has size at
most \(p+1\le s\), and the remaining, not yet introduced vertices \(B_0\)
have no edge to \(A\). Move \(\max(0,|B_0|-b)\) arbitrary vertices from
\(B_0\) to \(S_0\), producing \(S,B\). This is possible because
\(a+b+s\ge n\), and yields \(|S|\le s,\ |B|\le b\). Map \(A,S,B\)
injectively into \(L\setminus R,L\cap R,R\setminus L\), respectively.
Edges within each clique are allowed, and there is no \(A\)--\(B\) edge.

For any guest with \(m\le 2n+1\) edges, Corollary 1.4 of
*Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
Exponential Algorithms* (arXiv:2611.05146, Nov. 2026) gives
\[
 \operatorname{pw}(G)\le \tfrac7{48}m+o(n)
 \le \tfrac7{24}n+o(n).
\]
The error is uniform over graphs. Hence for sufficiently large \(n\) it is
enough to exhibit two cliques of union size at least \(n\) and intersection
size at least \((2n-1)/6\), even without assuming guest connectedness.

There is a stronger guest bound when \(G\) is connected:
\(\operatorname{pw}(G)\le n/4+o(n)\). Corollary 9.15 of the same paper
states \(\operatorname{pw}(J)\le (3m_J-2n_J)/16+o(n_J)\) for every graph
of minimum degree at least two. If \(G\) has a nonempty 2-core \(J\), every
component of the removed vertices is a tree attached by exactly one edge
to the core; pruning leaves preserves \(m_J-n_J=m-n\). Thus
\[
 \operatorname{pw}(J)\le
 \frac{n_J+3(m-n)}{16}+o(n_J)
 \le \frac{n}{4}+o(n).
\]
For a tree on at most \(n\) vertices, a centroid recursion gives pathwidth
\(O(\log n)\): delete a vertex leaving components of at most half the
size, concatenate their path decompositions, and add the deleted
vertex throughout. Insert each attached tree's decomposition at a bag
containing its core neighbor, keeping that entire core bag throughout
the insertion. Bag size increases by at most \(O(\log n)\), regardless of
the number of attached trees. If the core is empty, the connected graph
itself is a tree. This yields the stated bound, with uniform \(o(n)\).

## Weighted Andrásfai host lemma (all weights, all orders)

Let \(q=3k-1\) for an integer \(k\ge2\). The Andrásfai graph \(\Gamma_k\)
has vertices modulo \(q\), adjacent when their cyclic difference is in
\(\{k,k+1,\ldots,2k-1\}\). Consider a blow-up \(C\) replacing each vertex
by an independent class of positive size, each original edge by a complete
bipartite graph. Let \(N=|C|\) and assume \(\delta(C)\ge N/3\).

**Claim.** Either \(C\) has an independent set of size at least \(N/2\),
or there are two independent sets \(L,R\) with
\[
 |L\cup R|\ge N/2,\qquad |L\cap R|\ge N/6.
\]

Normalize the class sizes to positive real weights
\(a_i=|\text{class }i|/N\). They sum to one. Write
\[
 d_i=\sum_{j=0}^{k-1}a_{i+j},\qquad e_i=d_i-\tfrac13.
\]
The independent sets consisting of \(k\) consecutive classes have masses
\(d_i\), and these sets are precisely the neighborhoods of base vertices
(the neighborhood of class \(i-k\) begins with class \(i\)).
Consequently \(d_i\ge1/3\), so \(e_i\ge0\). If some \(d_i\ge1/2\), the
first conclusion holds. Assume henceforth \(e_i<1/6\) for every \(i\).

Every class is counted in exactly \(k\) of the windows, hence
\(\sum_i e_i= k-q/3=1/3\). More strongly the three successive windows
beginning at \(i,i+k,i+2k\) count every class once, and class \(i\)
twice, since \(3k=q+1\). Therefore
\[
 a_i=d_i+d_{i+k}+d_{i+2k}-1=e_i+e_{i+k}+e_{i+2k}.
 \tag{1}
\]

Use the circle \(\mathbb R/\mathbb Z\) with boundary points \(x_i\) in cyclic
order, whose successive gaps are \(a_i\). Thus \(x_{i+k}=x_i+d_i\) modulo
one. Let \(I_i\) denote the **closed**, positively oriented arc from \(x_i\)
to \(x_i+e_i\), allowing singletons when \(e_i=0\), and put
\(U=\bigcup_i I_i\).

We have the exact covering identity
\[
 U\cup(U-\tfrac13)\cup(U-\tfrac23)=\mathbb R/\mathbb Z.
 \tag{2}
\]
To see this, in each class cell \([x_i,x_{i+1}]\), the three arcs
\(I_i,\ I_{i+k}-1/3,\ I_{i+2k}-2/3\) occupy consecutive subintervals
of lengths \(e_i,e_{i+k},e_{i+2k}\), by the definition of \(d_i\).
Equation (1) says their union is the whole cell. All assertions are
modulo one, so also hold for the cell crossing the chosen origin.

**Circle lemma.** Any nonempty closed subset \(U\) satisfying (2) contains
two points separated by \(1/6\).

For suppose no \(z,z+1/6\) both lie in \(U\). Given \(z\in U\), use (2)
(equivalently the union of the shifts \(U,U+1/3,U+2/3\)) at
\(z+1/6\). It cannot belong to \(U\), nor to \(U+1/3\), since the latter
would give \(z-1/6\in U\). Thus it belongs to \(U+2/3\) and
\(z-1/2\in U\). Translation by \(1/2\) is an involution, so this yields
\(U+1/2=U\). Now \(U+1/6=U-1/3=U+2/3\), and \(U+2/6=U+1/3\).
Consequently \(U,U+1/6,U+2/6\) are three nonempty closed sets covering
the circle. They are pairwise disjoint: the first two and last two would
otherwise yield the forbidden difference \(1/6\), while
\(U+2/6=U-1/6\) by half-turn invariance. This contradicts connectedness
of the circle.

Choose \(z\in I_i\) and \(z+1/6\in I_j\) from the lemma. There are
\(0\le t_i\le e_i\) and \(0\le t_j\le e_j\) representing the
positions inside their respective arcs. Since each \(e_i<1/6\),
the forward circle distance from \(x_i\) to \(x_j\) is
\[
 b=\tfrac16+t_i-t_j,\qquad
 0<\tfrac16-e_j\le b\le\tfrac16+e_i<d_i.
\]
In particular \(j\ne i\) and the starting class \(j\) lies strictly
inside the \(k\)-window starting at class \(i\). Write \(j=i+r\) modulo
\(q\) with \(1\le r<k\). The two \(k\)-windows \(L,R\) starting at
\(i,j\) are independent sets. Their union is the contiguous arc of
\(k+r\) classes (fewer than \(q\)), and their overlap has \(k-r\)
classes. The forward mass \(b\) is precisely the mass in \(L\setminus R\).
It follows that
\[
 w(L\cup R)=b+d_j\ge\tfrac12,\qquad
 w(L\cap R)=d_i-b\ge\tfrac16.
\]
Multiplication by \(N\) proves the claim.

The weight argument is uniform in \(k\) and class sizes, and works even for
the boundary condition \(\delta(C)\ge N/3\). It does not depend on a
search over weights, bounded order types, or a regular blow-up.

## Application to Erdős 1182

For a guest on \(n\) vertices of at most \(2n+1\) edges and a triangle-free
host \(C\) of order \(N=2n-1\) that is a blow-up of some \(\Gamma_k\), assume
\(\delta(C)\ge N/3\). If the host has the first independent-set conclusion,
its integral size is at least \(n\) and the complement contains a clique
of size \(n\). Otherwise the second conclusion gives two cliques in
\(\overline C\) with union of integer size at least \(n\) and intersection
of size at least \((2n-1)/6\). This exceeds the guest pathwidth plus one
for all sufficiently large \(n\), using the uniform bound above.
The embedding lemma completes the proof for **all** such Andrásfai hosts.

The Brandt–Thomassé classification (or the stronger formulation in Theorem
1.2 of Łuczak–Polcyn–Reiher) says every maximal triangle-free graph
with minimum degree greater than one third its order is a blow-up of an
Andrásfai or a Vega graph. Thus, at ordinary-mathematics level, the dense
R3.H1 hypothesis is reduced to the Vega case. The sparser H2 and H3
regimes are not addressed here.

## Sources and scope

- Łuczak, Polcyn, Reiher, *Strong Brandt–Thomassé Theorems*,
  https://arxiv.org/abs/2406.10745 (Theorem 1.2, §4).
- *Path Decompositions of Sparse Graphs via Gaussian Sweeps and Faster
  Exponential Algorithms*, https://arxiv.org/abs/2611.05146
  (Corollaries 1.4 and 9.15).

The circle lemma, weighted neighborhood-pair proof, and embedding
application are derived here. No priority claim is made. The two cited
external theorems are ordinary published/preprint results; the proof is
not yet suitable as a kernel-verified Lean submission.
