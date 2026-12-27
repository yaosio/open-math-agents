# Multiplicity-11 rank-nine double-fibre state: projected centroid must vanish

Unconditional necessary condition, given the existing verified cap11 and Walsh cap16. NOT a proof cap10 or that A50 is impossible.

Suppose direction g has 11 pair representations. In F2^10/<g>, D consists of the eleven double fibres and S of 28 singleton fibres. As in previous high-multiplicity arguments, after subtracting the baseline2 and the extra double-double overlaps, R is a nonnegative integer histogram of total82, with for nonzero u
  fhat(u)^2 - 2 Dhat(u)^2 = 46 + 2 Rhat(u), f=2D+S, |fhat(u)|<=16.
The parity of the projected centroid character gamma determines fhat modulo4 (2 if gamma=0, 0 if gamma=1). In rank9 D, its affine relation code is a single nonzero even relation of weight4,6,8,10. Up to permutation and complementing the nonzero relation group, projected centroid functional cases are the forty normalized pairs (a,b) over zero-column and nonzero-column groups, with a+b even, a<=11−w, b<=w/2. The actual zero centroid is precisely (0,0). The star pair evaluation basis and singleton zero-column evaluations are valid character restrictions; independence modulo allones checked for each certificate.

Using a new three-marginal Fourier reconstruction solver, all 36 nonzero-centroid cases are ruled out by explicit seven-dimensional character projection certificates. The zero cases are not refuted by this step; there were no search caps in any refuted nonzero case. Each certificate is independently replayed by a different root join over all seven coordinate marginals (exact shared Fourier indices, reconstruct missing full-frequency value). All36 independently matched. Thus if D has affine rank9, a hypothetical A50 with multiplicity11 has centroid in span(g). In particular, with nonzero original centroid, the direction g must equal it.

## Three-marginal histogram join
For an arbitrary d-dimensional Fourier admissibility table, take projections along two coordinate axes and their sum. Their characters are the three hyperplanes which together cover all frequencies; the shared subspace is d−2. Join the histograms by their common d−2 marginal. For each four-cell square, if the common mass is t and the first-cell row, column, diagonal masses are A,B,C, then the corner is (A+B+C−t)/2. Equivalently C must lie in [|t−A−B|, t−|A−B|] and have the appropriate parity. Nonnegative integrality of all four cells is equivalent to this condition. This gives a simple, exact three-list join, rather than joining every coordinate marginal. An alternative exact root checker retains all-coordinate joins for independent verification.

On identical prior t11 singleton signature benchmarks, all Fourier histograms and SHA256 match exactly:
- d5 3,550 histograms, old symmetric indexed Python 2.062 seconds, new C++ triple marginal 0.010525 seconds (196x).
- d6 26,329 histograms, old 16.097 seconds, new 0.116134 seconds (139x).
Wall time on same cloud computer, but improvements combine algorithm and compiled implementation; not an isolated algorithm-only benchmark. All 40 centroid types pass d<=6 with the star-basis selections; d7 excludes36 nonzero types. For zero-centroid w4 a d8 certificate has been found (separate independent replay pending at time of writing); w6,w8,w10 remain open.

Replay a50_t11_rank9_three_screen.cpp with argument7, then verify_a50_t11_rank9_three_screen.cpp from its complete result list. Source and explicit certificates included. Ordinary exact computation, not Lean.

Additional exact root d8 result for zero-centroid relation weight4 has no caps (eight evals 1,2,4,8,16,32,64,384); independent alternative local-histogram replay still underway. The chronological d8 pass on other zero-centroid types was interrupted after the first verified computational result because subsequent cases were expensive; no claims about the other three.
