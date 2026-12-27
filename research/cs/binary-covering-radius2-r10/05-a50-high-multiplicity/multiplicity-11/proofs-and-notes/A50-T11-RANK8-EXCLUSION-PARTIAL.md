# Multiplicity 11, affine rank-eight double fibres: only two normalized cases left

Conditional on the proved global cap11 and Walsh cap16. Not a cap10 proof.

For t=11, projected R mass82 and the affine span of D of codimension1 yields a nonzero constant character h. The prior exact constraints give three possible residual split masses: 5/77 (already independently excluded),33/49 with gamma(h)=1, or18/64 with gamma(h)=0. The affine relation code of D has dimension2, minimum nonzero relation weight4 and even. Enumerating its eleven generator columns over F2^2 modulo permuting the three nonzero types yields the twelve zero/nonzero multiplicity groups explicitly listed in the certificates. If gamma(h)=1, choose all tested character lifts in gamma=0; if gamma(h)=0, allow all normalized group centroid counts, including conservative extra patterns (315 total).

Generalize the three-marginal join to paired Fourier histograms for the two h-halves. For fixed projected residual row t, use exactly feasible axis-splittings whose two Fourier coefficients are jointly admissible. Both halves must have nonnegative square-cell reconstructions, using the same three coordinate hyperplanes. Cache exact projection rows; use local lifting above the common marginal, stop on any feasible full row, and never label a cap as impossible.

Results:
* All12 groups at split33/49, gamma(h)=1, have explicit dimension-six projection contradictions. All12 independently replayed using all-coordinate marginal matching instead of three projections at the final check.
* At split18/64, 313 of315 normalized (group,centroid-count) cases have explicit projection contradictions of dimension<=6. All313 independently replayed by the separate all-coordinate marginal solver.
* The two surviving conservative cases are zero centroid and relation generator populations (0;5,5,1) or (0;7,3,1). No search caps among the 325 exact refutations.

Thus if t11 and D rank8, the constant split must be18/64, projected centroid vanishes, and relation populations must be one of only two types, pending further closure. These complement the rank9 nonzero-centroid exclusions. Exact ordinary certificates and replay source supplied, not Lean.
