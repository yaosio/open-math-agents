# Degree-completion: induced 6-regular supergraph with at most 2n vertices (n>=7)

**Ordinary theorem candidate.** An n-vertex simple graph G of maximum degree <=6 embeds as an induced subgraph of a simple 6-regular graph on at most n+max(7,n) vertices, and at most 2n vertices when n>=7. More precisely add

    m = max(7,ceil(D/6)), where D = sum_v (6-deg_G(v)).

An already regular graph requires no added vertices. This improves the existing R1 eight-copy extension (8n vertices) in size, by up to a factor four for n>=7. Not a proof of the root; reduces size blowup in regular-only finite searches and demonstrates simpler general degree regularization.

## Proof

Let d_v=6-deg_G(v), D=sum d_v=6n-2|E| even. Introduce m new vertices numbered 0,...,m-1. In any fixed order of original vertices, allocate d_v consecutive positions of a cyclic list of the m new vertices, continuing where the preceding vertex stopped, and join v to those new vertices. Because d_v<=6<m, no original vertex gets a duplicated neighbor. By construction every original vertex now has degree exactly six. The new vertices have cross-degrees c_j in {floor(D/m),ceil(D/m)} (round-robin allocation). Since m>=ceil(D/6), every c_j<=6.

We must add a simple graph on the new vertices with degrees r_j=6-c_j. They are nonnegative, at most6<=m-1, differ by at most one, and sum R=6m-D is even. An almost-regular degree sequence with these properties is graphical by the following elementary argument. Among all simple graphs on m vertices with exactly R/2 edges, choose one minimizing the sum of squared degrees. Such graphs exist because 0<=R/2<=binom(m,2). If vertices x,y have degrees dx>=dy+2, then some neighbor z of x, distinct from y, is not adjacent to y. Otherwise N(x) minus {y} would be contained in N(y) minus {x} when xy is an edge, or N(y) if not, contradicting the degree gap. Switch xz to yz. This is simple, preserves the number of edges, and changes the objective by (dx-1)^2+(dy+1)^2-dx^2-dy^2=-2(dx-dy-1)<0. Contradiction. Thus its degrees differ by at most one. Their sum R uniquely determines the multiset of degrees; relabel new vertices to align with prescribed r_j. This creates exactly the residual degrees. No original-original edges were changed, so the original embedding is induced.

Since D<=6n, m<=max(7,n). Construction is polynomial: start with any graph with R/2 edges, repeatedly balance the degrees as above; integer objective decreases by >=2 per switch and is initially O(m^3). Matching degree multisets is trivial.

The same proof works for general even maximum degree Δ with m=max(Δ+1,ceil(D/Δ)); for odd Δ also enforce m≡n mod2 (adding at most one). No novelty claim; the argument is elementary and directly improves the existing target reduction's size bound.
