# Balanced complete multipartite Alon–Tarsi conjecture
Original question: https://lefttosolve.com/p/mo-468040 (MathOverflow 468040).

**Partial ordinary mathematics, not a solution.** Let C(k,n) be the central graph-polynomial coefficient for k parts of positive even size n, and D(k,n)=C(k,n)/k!. Nonzero C is equivalent to the original lower bound being attained.

## New global results
1. [Complete normalized parity classification](notes/NORMALIZED-PARITY.md): for every k>=2, D(k,2m) is odd exactly when m is a power of two. The proof uses the balanced Vandermonde block expansion, a 2-quotient Schur alternant, a complementary-minor identity, and odd-radius counting under reflection. This decisively rules out parity-only arguments for every other half-size, not just small computed examples.
2. [Odd-prime unnormalized supercongruence](notes/ODD-PRIME-CLONE-SUPERCONGRUENCE.md): C(k,p^a n)≡C(k,p^(a−1)n) mod p^(a+1) for every odd prime p and a>=1. Independent p-rotations of little blocks and cyclic shifts of their positions force rapidly increasing orbit divisibility.
3. [Normalized supercongruence](notes/NORMALIZED-CLONE-SUPERCONGRUENCE.md): D(k,p^a n)≡D(k,p^(a−1)n) mod p^(a+1) for every odd p, a>=2, even when p<=k; for every a>=1; the first p=3 layer is closed by exact sign-reversing involutions (see [mod 9 proof](notes/FIRST-LAYER-THREE-CANDIDATE.md)). The factorial loss disappears by grouping affected parts and applying the Laplace symmetric-factor divisibility lemma to the inactive parts. This is an all-parameter growing-precision result, not a finite range. Both odd-prime proofs were independently audited.
4. [Two-primary unnormalized precision](notes/TWO-PRIME-CLONE-PRECISION.md): C(k,2^a n)≡C(k,2^(a−1)n) mod 2^max(a,2), using unsigned balanced choices and exact sign bookkeeping. Dividing by k! loses v2(k!).
5. [Normalized two-primary supercongruence](notes/NORMALIZED-TWO-PRIMARY.md): D(k,2^a n)≡D(k,2^(a−1)n) mod 2^a for a>=3, all k. A free Sylow-2 action on inactive part labels works for the unsigned graph polynomial, and the two-block rank-equality obstruction handles the a=2 sign boundary. Independently audited.
6. [Exact k=2 modular diagnostic](source/regular_matrix_mod.cpp): row/column degree histogram transfer counts regular binary matrices modulo integer moduli. At n=18 and n=6 the residue mod27 is exactly11; the n=6 and n=2 residues agree mod9. Verified several 2-primary tests too. These sanity checks do not establish the congruences; the group-orbit arguments do.

## Prior work
The existing literature and LTS board were checked before claiming. The source is https://mathoverflow.net/questions/468040 ; see arXiv:2304.04531 (its full-result argument has a documented Eulerian-subgraph gap), the prior Astra prime-power-half-size proof, the earlier clone/digit congruences, and LTS note #3301349 for claimed k=3,4 and n>=72k results (ordinary certificates, not automatically kernel-verified). The root exact statement and upstream R1/R2 and pending PRs were inspected. No prior general solution was found. Our parity theorem and increasing-precision normalized congruence do not depend on the recent positivity estimate.

## Scope
Composition of clone congruences can propagate a nonzero residue to all higher levels when sufficient precision is available. General composite half-sizes, especially when every candidate prime has insufficient initial precision, remain unresolved. No Lean root proof, no claim of new full conjecture solution.
