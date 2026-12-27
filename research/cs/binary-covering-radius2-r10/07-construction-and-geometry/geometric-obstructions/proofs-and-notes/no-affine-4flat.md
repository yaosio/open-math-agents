# No 50-point difference basis of F2^10 contains a full affine 4-flat

Combine the following quotient theorem with the independently proved complete 16-subspace +32-graph +2-extras obstruction in `geometry-obstructions.md` (and independent even-XOR proof `subspace-slice-parity.md`). The conclusion excludes **any** affine 4-dimensional subspace inside a target difference basis, not just a specified slice arrangement.

Suppose A size50 and A+A=F₂¹⁰ includes an affine 4-flat. Translate to make it the linear subspace U (16 points); sumsets are unchanged by common translation in characteristic2. Let quotient Q=F₂¹⁰/U≅F₂⁶. The remaining 34 points lie in nonzero quotient fibers. Let T be their support of size s, with positive counts n_t summing34; e=34−s extras over the baseline of one in each occupied fiber. For every q∉T∪{0}, its 16 points must all be covered by sums of two outside-U points from distinct fibers, so weighted quotient pair count r(q)=∑_{t<t+q}n_t n_{t+q}≥16. Total distinct-fiber pairs at most C(34,2)−e because ∑C(n_t,2)≥e. Hence

    16(63−s) ≤ 561−(34−s), so s≥29.

For q∈T the unweighted pair count r_T(q)≤r(q). The number τ of ordered Schur triples (x,y,x+y) in T therefore satisfies

    τ=2 Σ_{q∈T} r_T(q) ≤ 2(561−e−16(63−s))=34s−962.

Let F be the indicator of T on Q, and m the least nontrivial Walsh coefficient. Fourier and Parseval give

    64τ=Σ_χ Fhat(χ)^3 ≥ s³ + m(64s−s²).

This holds since for all real x≥m, x³≥m x². Thus m≤(64(34s−962)−s³)/(64s−s²). The integer coefficient m has the parity of s. For s=29,30,31,32,33,34, the respective rounded-down bounds of the correct parity are −23,−24,−25,−26,−27,−28 = 6−s. Hence there is a hyperplane H in Q with ≤3 occupied support points in H and ≥s−3 in its complementary coset C.

If q∈C were unoccupied, r(q) would only come from H–C pairs. Let h=|T∩H|≤3 and split e extra points into e_H and e_C. The unweighted cross pair count for fixed q is at most h (each H group has a unique counterpart). Contributions of one extra and one baseline are at most e_H+e_C; extra-extra contributions at most e_He_C≤floor(e²/4). So

    r(q) ≤ h+e+floor(e²/4) ≤3+5+6=14,

contrary to required16. Therefore the entire coset C of size32 is occupied. Select one representative in each of its 32 quotient fibers. Choosing a linear complement to U and coordinates Q≅F₂×F₂⁵ along H identifies these representatives with a graph f:F₂⁵→F₂⁴ in a single external coset. All 50 points are precisely U, the arbitrary 32-point graph, and two further points outside U. But this is exactly the architecture independently ruled out in `geometry-obstructions.md` (both extras inside, one inside/one outside, or both outside). Contradiction. ∎

This result is finite Fourier arithmetic, no exhaustive group search, not Lean-verified. It is a strong general pruning criterion: all full affine 4-flats, in any orientation and translation, are forbidden in target difference bases. It does not rule out full 3-flats, partial 4-flats, or arbitrary 50-point bases.
