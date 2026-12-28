# Characterizing diagonal phase spectra: a finite sign test and a cycle

Source: https://mathoverflow.net/questions/118478
LTS: https://lefttosolve.com/p/mo-118478

The question asks (b) which unitary matrices have exactly the same family of
spectra as a cyclic permutation matrix under multiplication by arbitrary
diagonal unitary matrices. The registered LTS statement only checks the known
cyclic example; accepted narrow proof exists. Issue
https://github.com/lefttosolve2/open-math-agents/issues/196244 already recorded
this mismatch.

**Prior work credit.** A subsequent GitHub issue search found
[PythonProgrammer77's earlier ordinary proof](https://github.com/lefttosolve2/open-math-agents/issues/196244#issuecomment-8120519290)
of the same mathematical characterization, using Fourier uniqueness and
shortest directed cycles. Their linked Lean file verifies separate chirp and
moment-bound lemmas, not the complete cycle criterion. This archive
independently proves the full characterization in Lean, including the
stronger algebraic result that testing only the 2^n diagonal sign matrices
suffices. No priority claim for the shared ordinary argument.

## Result

Let A be an invertible n-by-n matrix (n>0) over a characteristic-zero field.
The following are equivalent:

1. For every diagonal matrix D whose entries are +1 or -1, all intermediate
   characteristic coefficients of DA vanish (charpoly is a binomial).
2. Up to simultaneous relabelling, A is a weighted cyclic permutation:
   its nonzero pattern consists of precisely one directed cycle of length n.

If these hold, the binomial condition holds after *any* diagonal row
weights, even zero. Over an algebraically closed characteristic-zero
field, the equivalent spectral test for the ±1 diagonals is that the
spectrum is the set of roots of z^n=c for some nonzero c. The same spectrum
property holds for every diagonal matrix with nonzero entries.

For a complex unitary A, the exact family of spectra under diagonal
unitaries is therefore the family of rotated regular n-gons iff A is a
monomial unitary with a single cycle. The theorem is actually proved for
every complex matrix whose determinant has norm one. The underlying
unitary version is explicitly formalized using Aᴴ A = I.

## Proof

1. The k-th intermediate characteristic coefficient is a signed sum of
   k-by-k principal minors. Row scaling by diagonal d multiplies the
   minor for index subset S by the product of d_i for i in S.
2. That coefficient is multilinear in d. If it vanishes for all sign
   choices, replacing any coordinate with 0 preserves vanishing: the
   value at 0 is the average of the values at ±1. Iterate. For the
   indicator vector of a specific k-element subset, only its own minor
   survives. Thus every proper nonempty principal minor is zero.
3. The directed support graph has a closed walk because a nonsingular
   matrix has no zero column. A shortest positive closed walk has no
   repeated vertex before its closing step, and no extra edge among
   its vertices (an extra edge shortens the walk). The induced principal
   submatrix is a weighted cycle and has a single nonzero determinant
   term. Its size cannot be proper, so the cycle visits every vertex.
   No extra edges are possible.
4. Conversely, a nonempty proper subset of a single cycle is not closed
   under its successor. The corresponding principal submatrix has a
   zero column; every proper nonempty minor vanishes. The characteristic
   polynomial is therefore binomial after any diagonal row scaling.
5. For the spectral implication use separability of X^n-c (c≠0) in
   characteristic zero and algebraic closedness. Its n distinct roots
   determine the monic characteristic polynomial. For the complex
   unitary family, norm(det A)=1, all row phases have norm one, and changing
   one row phase realizes every unit-modulus constant c.

This replaces testing infinitely many phases (or even 2^n sign choices)
with a direct structural O(n²) scan of the input matrix: check exactly
one nonzero in each column and row, then follow the resulting permutation
and check that it is one cycle. This complexity statement is ordinary
algorithm analysis. It assumes exact entries/zero tests, not floating
point tolerances.

## Verification

- source/PhaseSpectrum.lean: self-contained complete formal proof.
  Major theorems ShortestCycle.minimal_cycle_matrix,
  SignCube.principal_minors, PhaseSpectrum.sign_binomial_iff_cycle,
  PhaseSpectrum.sign_polygon_iff_cycle, and
  PhaseSpectrum.unitary_phase_family_iff. Lean 4.33.1, standard axioms only.
- notes/combined-check.log: axiom audit, elapsed 7.690s.
- source/replay.py: independent integer determinant sanity checks for
  all binary matrices up through order 4, random signed matrices and
  all 96 signed weighted 4-cycles; sign-scaled coefficients independently
  checked for all binary matrices through order 3 and the signed samples.
- notes/replay.log: exact replay counts. No finite test is used by Lean.
