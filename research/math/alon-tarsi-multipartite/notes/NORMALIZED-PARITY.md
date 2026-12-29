# Complete normalized parity classification

Let C(k,n) be the coefficient of ∏ x_v^d in the graph polynomial of the complete k-partite graph with n even vertices per part, d=(k−1)n/2. Let D(k,n)=C(k,n)/k!.

**Theorem.** For every k≥2 and m≥1, the normalized balanced coefficient D(k,2m) is odd if and only if m is a power of two.

This is a normalized parity classification, not a nonvanishing theorem. It identifies an obstruction to all parity-only strategies at other half-sizes, for arbitrary part counts.

## 1. Balanced block partitions

For a finite set S={s_1<...<s_r} of nonnegative distinct exponents, write λ(S) for the partition obtained by subtracting the staircase from these exponents (in reverse order). Equivalently its Schur polynomial satisfies

    det(x_i^{s_j}) = Vandermonde(x) * s_{λ(S)}(x)

up to the fixed orientation convention on the Vandermonde.

Expand the full kn-variable Vandermonde along the k part blocks of n rows, and divide by the within-part Vandermondes. The balanced graph coefficient becomes a signed sum over ordered partitions of {0,...,kn−1} into n-subsets S_i with equal sum n(kn−1)/2, with block factor

    K(S_i) = [x_1^d ... x_n^d] s_{λ(S_i)}(x_1,...,x_n).

The degree condition is exact: deg s_λ = Σ S−n(n−1)/2, which must equal nd, equivalent to Σ S=n(kn−1)/2. Since n even, exchanging two part blocks changes shuffle sign by (−1)^{n²}=+1. Thus D(k,n) is the same signed sum over unordered balanced partitions. Modulo 2 all shuffle signs are irrelevant.

## 2. Parity of one block via a 2-quotient alternant

Assume n=2m and split exponents of a block S into even 2a and odd 2b+1 labels. Since Schur polynomials are symmetric, substituting variables in duplicate pairs X,X over F₂ has the following coefficient property:

    [x_1^{2d} ... x_m^{2d}] s_{λ(S)}(X,X) = K(S) mod 2.

Indeed, independently exchange the two variables in each pair. If their exponents differ, the two associated terms become equal after substitution and cancel mod2; only equal paired exponents survive.

Now specialize over integers to X,−X. By alternant identity, pairing each row at x_i with its row at −x_i separates even and odd exponent columns. If S does not contain exactly m even and m odd exponents, the separated determinant vanishes (one parity has more columns than rows). If it does, write A={a:2a∈S} and B={b:2b+1∈S}, each with m entries. Dividing by the specialized Vandermonde gives

    s_{λ(S)}(X,−X) = ± s_{λ(A)}(X²) s_{λ(B)}(X²).

This follows directly by taking the even/odd row combinations and applying the same block separation to the Vandermonde with exponent set {0,...,2m−1}: determinant factors (including powers of 2 and ∏x_i) cancel. Polynomial identity over Q implies identity over Z.

Reducing mod2 makes X,−X identical. Therefore K(S) is zero mod2 unless parity counts are m,m, and in the latter case

    K(S) ≡ w(A,B):=[x_1^d ... x_m^d] s_{λ(A)}(X)s_{λ(B)}(X) mod2.

The weight w is symmetric in A,B. Balanced sum of S gives

    ΣA+ΣB=m(mk−1).

The quotient exponent sets A,B lie in {0,...,mk−1}.

## 3. Swap parity globally

Discard zero-weight partitions, and globally exchange each exponent 2a with 2a+1. Since every contributing block has m even and m odd exponents, balance is preserved. This involution exchanges each pair (A,B) with (B,A), preserving weight mod2.

Non-fixed partitions cancel. In a fixed partition, the A-sets partition {0,...,mk−1} into m-subsets, as do the B-sets; the two families coincide. The pairing of these sets is an involutive permutation, because swapping A,B leaves the unordered block family fixed.

Each two-cycle (A,B),(B,A) joins two distinct disjoint m-sets. Their union W is a 2m-set with ΣW=m(mk−1). Summing fixed partitions is equivalent to partitioning the quotient labels into fixed m-sets and unions W of two-cycle m-sets, and independently choosing an unordered split W=A⊔B with |A|=|B|=m. The product of weights for a two-cycle is w(A,B)²≡w(A,B) mod2. Hence the split-sum weight of W is

    F(W) = Σ_{unordered m+m splits W=A⊔B} w(A,B) mod2.

A fixed block A=B has weight coefficient of s_λ(A)(X)², zero in F₂ if d odd, and equal to K(λ(A),(d/2)^m) if d even.

## 4. Complementary-minor identity kills all two-cycles

For m≥2, take a generic m×2m matrix M over F₂. Sum det(M_A)det(M_B) over unordered complementary m+m column splits, selecting the representative with one distinguished column in A. Expand each determinant mod2 as a permanent. Each resulting monomial assigns all 2m columns to rows, exactly two distinct columns to each row. The row containing the distinguished column has its A/B choice fixed. Each other row independently chooses which of its two columns belongs to A. Thus each monomial occurs exactly 2^(m−1) times, even. The whole polynomial vanishes.

Evaluate M_{ij}=x_i^{w_j}, with W={w_1,...,w_{2m}}. Each minor equals a Vandermonde times its Schur polynomial (sign irrelevant). Divide by the common nonzero Vandermonde squared in the integral domain F₂[x_1,...,x_m]. It follows that

    Σ_{unordered splits} s_{λ(A)}(X)s_{λ(B)}(X) = 0 mod 2.

Take coefficient x_1^d...x_m^d: F(W)=0, for every d and m≥2. This proves that summing fixed involution partitions kills every two-cycle independently, regardless of parity of m or k. (The complementary-minor argument is the direct simplification supplied by the collaborating coordinator.)

We are left only with all-fixed pairings. If d odd, all contributions vanish. If d even, the reduced parity expression is

    U(k,m) = Σ_{unordered partitions into balanced m-sets A} ∏ K(λ(A),(d/2)^m),

where the m-sets partition {0,...,km−1} and have sum m(km−1)/2. In particular when m is even, this is exactly D(k,m) mod2 by Section 1, since d/2=(k−1)m/2. This proves the parity strip D(k,2m)≡D(k,m) for m even.

If m odd and k even, d odd, so D(k,2m) even for every odd m≥3. It remains to exclude U(k,m) for both k,m odd and ≥3.

## 5. Odd k, odd m: reflection and odd-radius counting

Let k,m odd ≥3, write m=2s+1, N=km, c=(N−1)/2. Center exponents by subtracting c, so every balanced block is an odd-size subset of {-c,...,c} with sum zero.

### 5.1 Necessary parity balance of a block with odd Kostka

For K(λ(A),(d/2)^m) odd, A must contain s exponents of one parity and s+1 of the other.

To see this, use duplicate variable pairs and one leftover variable: specialize s_λ(A) over F₂ at (X,X,z), |X|=s, and take coefficient x_i^d z^{d/2}. As before independently swapping each duplicate pair cancels unequal paired exponents, selecting the central weight. Lift to integer specialization (X,−X,z), then reduce mod2. In the numerator alternant, the s row pairs separate into s even-column rows and s odd-column rows. With just one leftover row z, determinant vanishes unless both parity classes have at least s columns, hence s and s+1. The denominator specialized Vandermonde is nonzero over Q[X,z], so vanishing numerator implies identically zero Schur. This proves the necessary condition.

The allowed unordered parity counts are unchanged by translating all exponents by c. Centered block sum zero requires an even number of odd exponents; hence that number must be the even member of {s,s+1}, namely 2 ceil(s/2).

### 5.2 Reflect centered exponents

Reflect each exponent about c, i.e. negate centered exponents. The central Kostka is unchanged: use centered alternant divided by centered Vandermonde det(x_i^{j−(m−1)/2}), then invert every x_i. Both numerator and denominator change by the same reversal sign when resorting exponents, and the constant term is unchanged. Equivalently this is Schur duality under complement/reversal of the exponent set.

Thus reflection acts on the unordered balanced partitions preserving weight; nonfixed cancel mod2. A fixed partition has exactly one reflection-invariant block, the block containing centered exponent0. Indeed every invariant odd-size block must contain0, and the unique block containing0 maps to itself. It consists of0 and s positive/negative radius pairs. Other blocks occur in (k−1)/2 distinct reflected pairs; their union contains m radius pairs, with one sign of each radius in each block (if a block contained both signs, it would overlap its distinct reflected block).

For every block of a contributing fixed partition, odd-weight necessity from 5.1 must hold. The self-complementary block consumes ceil(s/2) odd positive radii, since odd centered exponents occur in ± pairs. Each distinct reflected block pair consumes 2 ceil(s/2) odd radii, since one exponent per radius lies in either block. Therefore the total required number of odd positive radii is exactly

    ceil(s/2) + (k−1)/2 * 2 ceil(s/2) = k ceil(s/2).

But available positive radii are 1,...,c, whose odd count is ceil(c/2)=ceil((km−1)/4).

- If m≡1 mod4, then ceil(s/2)=(m−1)/4. The available count is required plus ceil((k−1)/4), strictly larger since k≥3.
- If m≡3 mod4, then ceil(s/2)=(m+1)/4. The available count is required minus floor((k+1)/4), strictly smaller since k≥3.

Both contradict exact partition of all radii. Therefore no reflection-fixed partition can have all central Kostkas odd, so U(k,m)=0 mod2.

## 6. Finish parity classification

The n=2 case D(k,2)=1 is elementary (every balanced two-exponent block is one complementary pair, weight1, shuffle sign +). For arbitrary m, repeatedly strip factors2 using Section 4 (when m even). If odd residual1 we get parity1. Otherwise odd residual≥3, and:
- k even: d odd, all-fixed blocks Frobenius-vanish;
- k odd (necessarily k≥3): the reflection/odd-radius contradiction of Section 5 applies.

Thus D(k,2m) is odd iff m is a power of two, for every k≥2.

## Scope

No claim of a positive lower bound or nonzero coefficient for composite m follows from this congruence. It identifies a rigorous barrier to parity-only strategies for every part count. The proof uses finite alternant identities, complementary minors modulo2, and a reflection involution with exact radius counting; no numerical computation is needed.
