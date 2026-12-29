# First two layers of the normalized 2-primary clone congruence

**Ordinary theorem, independently audited.** This closes the remaining a=1,2 cases of NORMALIZED-TWO-PRIMARY.md, giving D(k,2^a n)≡D(k,2^(a−1)n) mod 2^max(a,2) for every a>=1, k>=2 and positive even n.

The key new observation is that the combined bottom rotations/part-permutation stabilizer can only project to permutations of completely active parts.

## First-layer bound including affected-part permutations

At a=1, each original vertex has one little block of two clones. For the fixed affected-part set of size r, define Q^+, Q^− and the inactive unsigned graph polynomial as in NORMALIZED-TWO-PRIMARY.md. In addition to independent bottom rotations N on little blocks in affected parts, act by a Sylow 2-subgroup T of the pure permutations of the r affected parts (the within-part labels matched identically). The entire group is N ⋊ T; it preserves monomial coefficients of Q (all inactive contributions unchanged), balance, exact affected status and the sign. Sign invariance uses the even size2n of each part.

For a particular nonfixed choice, the N-orbit rank is d and there are R active little blocks, with d>=max(2,ceil(R/2)) as before. Let f be the number of affected parts in which EVERY one of the n little blocks is active. Let H be the stabilizer in N ⋊ T and π(H) its projection into T.

We claim π(H) fixes every affected part having at least one inactive little block. For σ∈π(H), choose a lift g∈H. The active-coordinate set is invariant under N rotations and equivariant under pure part permutations (N is abelian and the part permutation matches block labels). Thus if σ moves a part with inactive little block at local label j, every part in its σ-cycle has inactive little block j. Since σ is a permutation in a 2-group, that cycle has length 2^b with b>=1. The stabilizing permutation g^(2^(b−1)) swaps two opposite parts in the cycle, and swaps their j little blocks, possibly rotating the two clone labels internally. The matrix between those two inactive little blocks is constant: independent bottom rotations of each block fix the choices. Swapping the two blocks reverses all selected endpoints in that constant matrix, impossible. This contradiction proves the claim.

Consequently |π(H)| divides a power of2 at most 2^v2(f!). The size of the N ⋊ T orbit is

    2^d · |T| / |π(H)|,

so its valuation is at least d+v2(r!)−v2(f!).

We always have d−v2(f!)>=2. If f=0 this is d>=2. If f>=1 then R>=nf>=2f. For R>2f, d>=f+1 and v2(f!)<=f−1. If R=2f and d>R/2, same conclusion. If R=2f and d=R/2, the annihilator basis must consist of disjoint two-coordinate supports (as in the previous rank-equality proof); every support-at-most-two generator belongs to a single such pair, so every active block has only one nonconstant incident matrix and balance forces it constant, contradiction.

Thus every monomial coefficient of Q^+ and Q^− is divisible by 2^(v2(r!)+2); their difference counts negative choices twice and is divisible by 2^(v2(r!)+3).

Apply the free Sylow-2 lemma to the inactive unsigned polynomial times these symmetric quotients, giving extra 2^v2((k−r)!) factors. Sum over binom(k,r) affected sets and divide by k!: all factorial valuation losses disappear. Every nonfixed normalized contribution is divisible by4, and unsigned-minus-signed by8. Bottom-fixed choices correspond to smaller unsigned choices. Hence

    U_1/k! ≡ U_0/k! (mod4),
    C_1/k! ≡ U_0/k! (mod4),
    (U_1−C_1)/k! ≡0 (mod8).

## Unsigned-to-signed at the base level

For ANY even positive part size, use a pure-part Sylow-2 group T of S_k, matching within-part labels. Its action on endpoint choices (including the negative ones) is free: if a nontrivial stabilizer existed, it would contain an involution exchanging two parts and flipping the endpoints of a matched-label edge.

Choose a fixed-point-free involution τ of within-part labels, applied identically in every part, commuting with T. It acts on T-orbits of negative balanced choices, preserving balance and signs as it never moves between parts. Claim this involution has no fixed orbit.

Suppose τ O=σ O for σ∈T and a negative orientation O. Since τ²=1 and τ commutes with σ, this implies σ² O=O, so σ²=1 by freedom of T. If σ≠1, the involution τσ exchanges some vertices across distinct parts (because σ exchanges those parts), and reverses their joining edge's selected endpoint. It cannot stabilize O, contradiction. If σ=1 then τ stabilizes O. But every edge orbit of τ has length2 (each endpoint changes local label, parts unchanged); a fixed orientation makes the same earlier/later selection in each paired edge, so its total sign is positive. This contradicts O negative.

Thus there are an even number of negative T-orbits, and the number of negative orientations is divisible by 2^(v2(k!)+1). Therefore

    (U−C)/k! ≡0 (mod4)

for every even part size. Together with the preceding a=1 congruences this proves D_1≡D_0 mod4.

At a=2, the prior normalized signed/unsigned congruences give C_2/k!≡U_1/k! mod4, and the stronger difference estimate just obtained gives U_1/k!≡C_1/k! mod8. Thus D_2≡D_1 mod4. For a>=3 the earlier proof applies. This completes the stated normalized two-primary precision for all layers, as independently audited.

This remains a congruence theorem, not a full nonvanishing proof.
