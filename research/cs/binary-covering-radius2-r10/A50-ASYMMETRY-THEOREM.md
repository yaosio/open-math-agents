# Any 50-point difference basis of F2^10 has trivial affine automorphism group

Conditional theorem (does not assert existence or nonexistence): suppose A has exactly 50 distinct points and A+A=F2^10. Then its affine stabilizer is the identity. This is an ordinary mathematical/computational proof using reproducible finite searches, not Lean.

A spans the entire space affinely, since all differences are covered. The finite affine group AGL(10,2) has order 2^10 product_{i=0}^9(2^10-2^i); its prime divisors are 2,3,5,7,11,17,31,73,127. By Cauchy's theorem, any nontrivial stabilizer contains an element of prime order. An odd-prime-order affine transformation has a fixed point, by averaging any odd-length orbit in characteristic 2; translate it there. The nontrivial irreducible modules for a prime p have dimension ord_p(2), by the Frobenius orbits on primitive p-th roots. Every moving point has orbit length p. If fixed dimension f, the number a of selected fixed points satisfies a congruent 50 modulo p and a<=2^f.

- p=2: all ranks 1 through 5, including fixed-free involutions, are excluded in A50-RANK5-INVOLUTION-CLOSURE.md and its referenced lower-rank arguments.
- p=3: A50-ORDER3-ALL-CLOSURE.md and A50-ORDER3-FIXED4-CLOSURE.md exclude every possible fixed dimension (0,2,4,6,8).
- p=5: A50-ORDER5-EXCLUSION.md covers both possible moving dimensions and all irreducible multiplicities.
- p=7: agent-order7-symmetry.md covers all fixed dimensions (1,4,7) and scalar/mixed actions. The mixed-action search was independently rerun with full 1024-bit point difference masks rather than orbit masks, reverse indexing/branch order. 4,063,997 penultimate branches and 193,366 full leaves: no cover. Reproduce with g++ -O3 -march=native verify_a50_order7_mixed.cpp -o /tmp/order7audit && /tmp/order7audit.
- p=11: moving dimension 10, fixed dimension 0; a=6 mod11 exceeds 1.
- p=17: moving dimension 8, fixed dimension 2; a=16 mod17 exceeds 4.
- p=31: moving dimensions 5 or 10. Fixed dimension 0 is impossible as a=19 mod31. Fixed dimension 5 forces 19 fixed points and one whole orbit of 31 moving points. For each of the 32 fixed-coordinate labels, every nonzero W point must be covered. The one moving orbit gives at most 19 labels by fixed-point + orbit, plus label zero from its internal differences, not 32. Thus impossible irrespective of the chosen irreducible.
- p=73,127: all 50 points must be individually fixed because p>50; affine spanning forces the identity.

Therefore every possible prime-order nonidentity stabilizer element is excluded. A candidate cannot have any nontrivial affine symmetry, even of odd order. This removes all symmetric construction strategies as possible full witnesses, but does NOT remove arbitrary asymmetric sets or settle whether the minimum is 49 or 50 columns.
