# Normalized clone-to-power coefficient congruence (ordinary theorem)

Let P_{k,m} be the part-ordered graph polynomial with k equal parts of even size m, and d0=(k−1)m/2. For every prime p (including 2), set

    E_p(k,m) = (1/k!) [∏_{v∈K_{k×m}} x_v^(p d0)] P_{k,m}(x)^p.

This is an integer. Then

    D(k,pm) ≡ E_p(k,m) (mod p^(v_p(m)+1)).

The left coefficient lives in pkm variables and has polynomial degree p² times that of P_{k,m}. The right modular computation lives in km variables and degree p times that of P_{k,m}; no factorial-division precision is lost. At p=2 it is a positive squared norm:

    E_2(k,m) = (1/k!) ∑_e coeff_e(P_{k,m})² > 0.

The congruence transfers nonzero modular residues of the smaller power calculation, but positivity of E_2 alone need not imply D nonzero. No claim of unrestricted nonvanishing.

## A higher-precision Schur block identity

For an exponent subset S of size pm, as in the balanced Vandermonde block expansion let K(S) be the coefficient of the uniform monomial of exponent d=p d0 in s_{λ(S)}. Work over the cyclotomic integer ring Z[ζ], ζ a primitive pth root (ζ=−1 for p=2).

Substitute the pm variables by m groups (x_i,ζx_i,...,ζ^(p−1)x_i), then extract the coefficient ∏ x_i^(pd). A monomial contributes only if every group has exponent sum pd. Independently rotate the cyclic order of exponent positions inside each group. Coefficients are unchanged by symmetry of Schur; the root-of-unity phase is unchanged because the group sum is a multiple of p. A nonuniform group has orbit size p (p prime), and the j nonuniform groups give orbit size p^j. For a fixed j all choices of which j groups are nonuniform give identical weighted sums by permutation symmetry of the groups, since each group has the same target pd. Thus nonuniform contribution is divisible by binom(m,j) p^j in Z[ζ]. For j>=1,

    v_p(binom(m,j)) + j >= v_p(m)−v_p(j)+j >= v_p(m)+1,

using j binom(m,j)=m binom(m−1,j−1). The entirely uniform term is K(S) times the phase ζ^(m d p(p−1)/2)=1, because p odd, or because m even when p=2. Therefore the specialized coefficient equals K(S) modulo p^(v_p(m)+1).

The specialization of the alternant det(X_i^e) now separates exponent residues by applying the p×p Fourier transform to each variable group's rows. If the residue classes in S do not all have m labels, the determinant is zero. Otherwise set A_r={a:pa+r∈S}, r=0,...,p−1. In the same row transform on the denominator Vandermonde, all factors, including the products of x_i powers, cancel; comparing column shuffles gives

    s_{λ(S)}(specialized X)= ε(S)/ε(S_standard) ∏_r s_{λ(A_r)}(X^p),

where ε indicates the sign of reordering its increasing exponent list by residue r (then increasing quotient), and S_standard={0,...,pm−1}. This identity is exact in the cyclotomic fraction field and both sides are integer polynomials in X. Extracting gives K(S) ≡ sign × [∏ x_i^d]∏_r s_{λ(A_r)}(X) modulo p^(v_p(m)+1); when residue counts unequal, K(S)≡0. The integer congruence follows since Z[ζ] is free over Z with basis including1.

## Assemble the normalized exponent partitions

D(k,pm) is the signed sum over unordered balanced partitions of exponent labels 0,...,pkm−1 into k blocks of size pm, as before. Apply the block congruence to each factor. Now each surviving block supplies m quotient exponents for each residue r, and the r-th family of quotient sets partitions 0,...,km−1. The sum condition on original S is equivalent to the total Schur product having the required degree, so can be left to the uniform coefficient extraction.

The product of the original shuffle sign and individual residue-separation signs equals the product of the p quotient-family shuffle signs. Indeed sorting the full standard list by residue has sign (−1)^[binom(p,2) binom(km,2)], sorting each block standard list has sign (−1)^[binom(p,2) binom(m,2)], and moving residue groups of size m past each other is even. Their ratio is also even because binom(km,2)−k binom(m,2)=binom(k,2)m² and m even.

The resulting sum is precisely the uniform coefficient of the product of p copies of P_{k,m}, divided by k!: expand each copy by its Vandermonde Laplace block partitions, then quotient the p ordered exponent partitions by simultaneous permutation of the k part blocks. The action is free (already on the first exponent partition since its blocks are disjoint distinct sets), the uniform coefficient is invariant and every orbit has k! equal signed terms. This proves integrality and congruence without dividing a previously established unnormalized congruence.

## Squared norm at p=2

Every vertex of K_{k×m} has degree 2d0 and the total edge count k(k−1)m²/2 is even. Hence ∏ x_v^(2d0) P_{k,m}(x^{-1})=P_{k,m}(x); complementary exponent coefficients c_e and c_{2d0−e} agree. The central coefficient of the square is therefore ∑ c_e², strictly positive because the graph polynomial is nonzero.

This supplies a genuinely smaller-space modular computation, not a proof that the original central coefficient must be nonzero. The modular modulus depends on the p-adic valuation of m, and may itself divide the positive squared norm.
