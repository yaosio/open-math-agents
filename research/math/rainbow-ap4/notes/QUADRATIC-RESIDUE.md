# Quadratic-character half-set: uniform positive crossing density

## Statement

Let p≥11 be prime, q=⌊p/4⌋, and let χ be the quadratic character on F_p, with χ(0)=0. Let V be either nonzero quadratic residues or nonresidues, with 0 arbitrarily included or excluded. More generally V may be any affine image of such a set. Put U=F_p∖V, and join distinct x,y∈U when some 4AP consists of x,y and two vertices of V. Denote this graph by H(V).

For every x∈U other than the affine image of 0,
    |deg_H(V)(x) − 49p/128| ≤ 67√p+10.
In particular, for any balanced partition U=A∪B with |A|,|B|∈{q,q+1}, the number of crossing pairs is at least
    (|A|−1)(17p/128−67√p−10)
whenever the second factor is positive. This is 17p²/512−O(p^{3/2}), and for p≥2,000,000 is greater than p²/100. Each such pair gives one or more 4APs of color pattern A,B,V,V; distinct crossing pairs produce distinct 4AP vertex sets. Thus an arbitrary balanced split of U has uniformly positive density of the desired pattern.

This is a genuine uniform theorem for character-defined half-sets, not a claim for unrestricted V.

## Proof

Affine transformations preserve 4APs, so normalize the center to 0. Fix x∈U with x≠0. For y∈F_p, complete the pair x,y to a 4AP in all six ways. With the affine parametrization L_t(y)=x+t(y−x), the nine completion positions and their witness edges are:

    (2,3), (−1,−2), (−1,2),
    (1/2,3/2), (1/2,−1/2),
    (1/3,2/3).

A completion gives the desired AP exactly when its two positions both belong to V, assuming y∈U and y≠x. The nine vertices and six witness edges form the disjoint union of paths P4,P3,P2: P4 is 3—2—(−1)—(−2), P3 is (3/2)—(1/2)—(−1/2), P2 is (1/3)—(2/3).

Include t=1, the endpoint y, alongside these nine t values. For p≥11 all ten rational coefficients have distinct, nonzero reductions: denominators divide 6, and direct cross-multiplication of distinct pairs gives nonzero integer differences of absolute value ≤8. Each affine form has its single root y=x(1−1/t); because x≠0, these ten roots are all distinct.

For a vector of ten independently uniform signs s_t∈{−1,1}, let F(s) be the indicator that the sign at t=1 represents membership in U and some witness edge has both endpoint signs representing membership in V. There are 8 independent vertex subsets of P4, 5 of P3, and 3 of P2. Consequently
    E F = (1/2) [1 − (8·5·3)/2^9] = 49/128.
This calculation works for either quadratic sign designating V.

Write the finite Walsh expansion
    F(s)=∑_{I⊆[10]} F̂(I) ∏_{i∈I}s_i.
The constant coefficient is α=49/128 and Parseval gives ∑_{I≠∅} F̂(I)^2=α(1−α), since F²=F.

Apply the classical multiplicative Weil bound: if a polynomial over F_p is, up to constant, squarefree with k≥1 distinct roots, then the absolute value of the sum of its quadratic character over F_p is at most (k−1)√p. (Standard reference: Lidl–Niederreiter, *Finite Fields*, theorem 5.41.) For each nonempty I the polynomial ∏_{i∈I}L_i(y) is squarefree with |I| distinct roots, by the root computation above. Thus
    |∑_y F(χ(L_1(y)),...,χ(L_10(y))) − αp|
    ≤ √p ∑_{I≠∅} |F̂(I)| (|I|−1)
    ≤ √p sqrt[α(1−α) ∑_{k=2}^{10} binom(10,k)(k−1)^2]
    = √p sqrt[(49·79/128²)·18,943]
    < 67√p.
The second inequality is Cauchy–Schwarz. The value 18,943 follows from the second moment of Binomial(10,1/2), subtracting the k=0 term from the complete sum.

At the at most ten y where a form vanishes, the Walsh multilinear extension takes a value in [0,1] (replacing a zero coordinate by the average over its two signs). Its discrepancy from actual membership-based success is therefore at most one per root, regardless of whether 0 is in V. At y=x, all forms equal x∉V, hence the completion indicator vanishes even though the AP would be trivial. At all other y with nonzero forms the computed success indicator is exactly 1 for graph neighbors and 0 otherwise. This proves the degree bound including the +10 error.

Each noncentral x∈A has at most |A|−1≤q≤p/4 neighbors in A. Subtracting these from the degree lower bound gives at least 17p/128−67√p−10 neighbors in B. There is at most one exceptional center in A. Summing over A gives the stated lower bound (no double counting of crossing pairs). For p≥2,000,000 one has 67√p+10≤17p/256, and |A|−1≥p/5, yielding ≥17p²/1280>p²/100.

## Scope and possible extension

The central x=0 genuinely can fail to have edges, because L_t(y)=ty all have the same root, destroying sign independence. When the multipliers −1,2,3 are all quadratic residues, a nonresidue y gives every completion form nonresidue, so if V is the nonzero residues and 0∈U, the central vertex is isolated. The proof avoids rather than hides this exception.

If V is defined by χ(P(z))=1 or −1 for a fixed polynomial P of degree D, with arbitrary treatment of roots, the same argument applies whenever for each nonempty subset I of the ten positions the polynomial ∏_{t∈I}P(L_t(y)) is not a constant times a square and has at most D|I| distinct roots. In that case the character sum bound is O_D(√p), and outside ≤10D roots the same Walsh argument gives degree 49p/128+O_D(√p). If the hypothesis holds for all but O_D(1) x, arbitrary balanced splits have the same asymptotic positive crossing density. This conditional extension is not an assertion that every polynomial P has the required independence.
